import Successor
open Successor

def parse (line : String) : IO (List Nat) := do
  let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError "unsigned fields")
  return xs

def candidate (xs : List Nat) : IO Candidate := do
  let first :: old :: post :: reason :: count :: fields := xs
    | throw (IO.userError "header")
  if first > 1 then throw (IO.userError "segment flag")
  let mut fields := fields
  let mut txs := []
  for _ in [:count] do
    let a::b::c::p::h::lt::fee::abort::exit::bounce::input::n::rest := fields
      | throw (IO.userError "event")
    if rest.length < n then throw (IO.userError "outputs")
    txs := (⟨a,b,c,p,h,lt,fee,abort,exit,bounce,input,rest.take n⟩ : Block.Tx) :: txs
    fields := rest.drop n
  unless fields.isEmpty do throw (IO.userError "extra fields")
  return ⟨first == 1,old,post,reason,txs.reverse⟩

def transition (chain : List Candidate) (s : State) (xs : List Nat) : IO (Nat × State) := do
  match xs with
  | [0,p,d] =>
    if d > 1 then throw (IO.userError "durability")
    let some b := chain[p]? | throw (IO.userError "block position")
    return ((evaluate b).code,step chain s (.block p b (d == 1)))
  | [1,p,m,d] =>
    if d > 1 then throw (IO.userError "durability")
    return (0,step chain s (.ack p m (d == 1)))
  | k::fields =>
    if k == 3 && fields.isEmpty then
      return (0,restore chain 0 s.q.done s.q.box.claimed.length)
    unless k == 2 || k == 4 do throw (IO.userError "action")
    let b ← candidate fields
    -- In a refusal probe, supply the candidate itself at the next slot.
    -- This isolates validation and linkage from the immutable identity guard.
    let plan := if k == 2 then chain.take s.q.done ++ [b] else chain
    return ((evaluate b).code,step plan s (.block s.q.done b true))
  | _ => throw (IO.userError "missing action")

def witness (xs : List Nat) : IO (Candidate × RootUpdate.Evidence) := do
  let h::d::x::a::y::b::rest := xs | throw (IO.userError "witness")
  let data := rest.take 69
  unless data.length == 69 && data.all (· < 256) do throw (IO.userError "update bytes")
  let c ← candidate (rest.drop 69)
  return (c,⟨data,⟨h,d⟩,⟨⟨x,a⟩,⟨y,b⟩⟩⟩)

def roots (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  let mut cases := []
  for _ in [:n] do
    cases := (← witness (← parse (← stdin.getLine))) :: cases
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing witness")
  let rows := cases.reverse
  let chain := rows.map Prod.fst
  let mut s := initial 0
  for ((b,e),i) in rows.zipIdx do
    for bad in [
      {e with data := e.data.dropLast},
      {e with data := e.data ++ [0]},
      {e with data := 3 :: e.data.tail},
      {e with prev := {e.prev with depth := e.prev.depth + 1}},
      {e with children := {e.children with old := {e.children.old with hash := e.children.old.hash + 1}}},
      {e with children := {e.children with post := {e.children.post with depth := e.children.post.depth + 1}}}
    ] do
      if RootUpdate.guard b bad || decide (RootUpdate.submit chain s i b bad true ≠ s) then
        throw (IO.userError "accepted changed update")
    s := RootUpdate.submit chain s i b e true
    IO.println s!"{s.q.done} {s.ledger.root} {s.ledger.fees} {s.ledger.applied.length} {s.q.box.published.length}"

def accountEvents (xs : List Nat) : IO (Bool × List Causal.Event) := do
  let n::rest := xs | throw (IO.userError "missing count")
  let b ← candidate (rest.drop (5*n))
  if n != b.txs.length then throw (IO.userError "account event count")
  let mut details := rest.take (5*n)
  let mut rows := []
  for t in b.txs do
    let lt::kind::src::dest::created::tail := details | throw (IO.userError "header fields")
    if kind > 2 || ((kind == 0) != (t.input == 0)) || (kind != 0 && dest != t.account) then
      throw (IO.userError "message kind or destination")
    rows := (⟨t,lt,kind,src,dest,created⟩ : Causal.Event) :: rows
    details := tail
  return (b.first,rows.reverse)

def causal (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  let mut s := Block.empty 0
  for _ in [:n] do
    let (first,events) ← accountEvents (← parse (← stdin.getLine))
    if first then s := Block.empty 0
    let mut localAccounts := []
    let mut localCount := 0
    let mut priorCount := 0
    let mut forward := 0
    let mut backward := 0
    let mut unmatched := 0
    unless Causal.delivered events && Causal.delivered events.reverse do
      throw (IO.userError "incomplete delivery")
    for (e,j) in events.zipIdx do
      let account := e.tx.account
      if (s.last account).isSome then
        if localAccounts.contains account then localCount := localCount + 1
        else priorCount := priorCount + 1
        if (Causal.apply s {e with previousLT := e.previousLT + 1}).code != 8 then
          throw (IO.userError "accepted previous time")
      localAccounts := account :: localAccounts
      s := Causal.apply s e
      if s.code != 0 then throw (IO.userError "account continuity")
      if e.kind == 1 then
        match events.zipIdx.find? (fun row => row.1.tx.outputs.contains e.tx.input) with
        | none => unmatched := unmatched + 1
        | some (_,i) =>
          if i < j then forward := forward + 1 else backward := backward + 1
          for bad in [{e with created := e.tx.lt}, {e with src := 0}] do
            if Causal.delivered (events.set j bad) then throw (IO.userError "accepted changed delivery")
    let external := (events.filter (·.kind == 2)).length
    let missing := (events.filter (·.kind == 0)).length
    IO.println s!"{localCount} {priorCount} {forward} {backward} {unmatched} {external} {missing}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing account events")

def flowRecord (xs : List Nat) : IO BalanceFlow.Record := do
  let a::v::a'::v'::old::post::received::sent::fees::other::recovered::created::minted::
      returned::forwarded::body := xs | throw (IO.userError "missing value flow")
  let b ← candidate body
  return ⟨⟨a,v⟩,⟨a',v'⟩,old,post,received,sent,fees,other,recovered,created,minted,returned,forwarded,b⟩

def flows (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  let mut state := none
  let mut ledger := (initial 0).ledger
  for _ in [:n] do
    let r ← flowRecord (← parse (← stdin.getLine))
    if r.block.first then
      state := some r.old
      ledger := (initial r.block.old).ledger
    if (evaluate r.block).code != 0 || r.block.old != ledger.root then
      throw (IO.userError "unlinked block")
    for bad in [
      {r with old := {r.old with accounts := r.old.accounts + 1}},
      {r with post := {r.post with validators := r.post.validators + 1}},
      {r with collected := r.collected + 1},
      {r with returned := r.returned + 1},
      {r with forwarded := r.forwarded + 1},
      {r with minted := r.minted + 1}
    ] do
      if (BalanceFlow.step state bad).isSome then throw (IO.userError "accepted changed flow")
    if (BalanceFlow.step (some {r.old with validators := r.old.validators + 1}) r).isSome then
      throw (IO.userError "accepted different state")
    let some next := BalanceFlow.step state r | throw (IO.userError "value flow mismatch")
    let before := ledger.fees
    ledger := publish ledger r.block
    if ledger.fees + r.forwarded + r.created + r.importedFees != before + r.collected then
      throw (IO.userError "published charge")
    state := some next
    IO.println s!"{next.accounts} {next.validators} {ledger.root} {ledger.fees} {BalanceFlow.charges r}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing flow")

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let [n] ← parse (← stdin.getLine) | throw (IO.userError "size")
  if args == ["causal"] then return ← causal stdin n
  if args == ["flows"] then return ← flows stdin n
  if args == ["roots"] then return ← roots stdin n
  unless args.isEmpty do throw (IO.userError "mode")
  let mut blocks := []
  for _ in [:n] do
    blocks := (← candidate (← parse (← stdin.getLine))) :: blocks
  let chain := blocks.reverse
  let mut s := initial 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (code,t) ← transition chain s (← parse line)
    s := t
    let q := t.q.box
    let header := [code,t.ledger.root,t.q.done,t.ledger.fees,t.ledger.applied.length,
      q.published.length,q.claimed.length]
    let fields := header ++ t.ledger.applied ++ q.claimed ++ q.pending
    IO.println (String.intercalate " " (fields.map toString))
