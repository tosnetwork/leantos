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

def bounced (xs : List Nat) : IO Refund.Case := do
  let i::j::k::input::output::body := xs | throw (IO.userError "refund keys")
  let a::b::v::f::flag::back::lt::a'::b'::v'::f'::flag'::back'::lt'::tail := body
    | throw (IO.userError "refund messages")
  let old::post::cells::bits::time::rent::used::gas::nc::nb::keep::rest::rates := tail
    | throw (IO.userError "refund charges")
  let bit::cell::limit::flat::price::lump::bp::cp::frac::cmd := rates
    | throw (IO.userError "refund prices")
  let block ← candidate cmd
  let some x := block.txs[i]? | throw (IO.userError "missing sender")
  let some y := block.txs[j]? | throw (IO.userError "missing failure")
  let some z := block.txs[k]? | throw (IO.userError "missing receipt")
  if (evaluate block).code != 0 || y.input != input || z.input != output ||
      [flag,back,flag',back'] != [1,0,0,1] || rest != f' ||
      Transfer.RentPrices.due ⟨bit,cell⟩ ⟨cells,bits⟩ time 0 != rent then
    throw (IO.userError "refund inputs")
  return ⟨x,y,z,⟨a,b,v,f,true,false⟩,⟨a',b',v',f',false,true⟩,
    lt,lt',old,post,rent,used,gas,keep,⟨lump,bp,cp,frac⟩,⟨limit,flat,price⟩,⟨nc,nb⟩⟩

def refunds (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let r ← bounced (← parse (← stdin.getLine))
    unless Refund.check r do throw (IO.userError "invalid refund")
    let some o := Transfer.run (Refund.prices r) r.failed.account r.old
        (.internal r.input) (Refund.observed r) | throw (IO.userError "rejected refund")
    if o.bounce != .sent || o.out != some r.refund || o.fees != r.failed.fee ||
        o.balance != r.post || o.owed != 0 then throw (IO.userError "refund result")
    for bad in [
      {r with receipt := {r.receipt with prior := 0}},
      {r with receipt := {r.receipt with outputs := [1]}},
      {r with failed := {r.failed with aborted := 0}},
      {r with refund := {r.refund with bounce := true}},
      {r with refund := {r.refund with dst := r.failed.account}},
      {r with refund := {r.refund with value := r.refund.value + 1}},
      {r with refund := {r.refund with fwdFee := r.refund.fwdFee + 1}},
      {r with sent := r.failed.lt},
      {r with post := r.post + 1},
      {r with gas := r.gas + 1},
      {r with route := {r.route with lump := r.route.lump + 1}},
      {r with retained := r.retained + 1}
    ] do
      if Refund.check bad then throw (IO.userError "accepted changed refund")
    IO.println s!"{o.balance} {o.rentFee} {o.gasFee} {o.sendFee} {o.fees} {Transfer.heldBy o.out}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing refunds")

def accounts (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let key::h::p::lt::funds::h'::p'::lt'::funds'::count::rest ← parse (← stdin.getLine)
      | throw (IO.userError "account cursors")
    let block ← candidate (rest.drop (3*count))
    let txs := block.txs.filter (·.account == key)
    if count == 0 || txs.length != count || (evaluate block).code != 0 then
      throw (IO.userError "account subgroup")
    let mut fields := rest.take (3*count)
    let mut entries : List AccountPath.Entry := []
    for tx in txs do
      let prev::credit::sent::tail := fields | throw (IO.userError "account posting")
      entries := ⟨tx,prev,credit,sent⟩ :: entries
      fields := tail
    let es := entries.reverse
    let old : AccountPath.Cursor := ⟨h,p,lt,funds⟩
    let post : AccountPath.Cursor := ⟨h',p',lt',funds'⟩
    let some e := es.head? | throw (IO.userError "empty account")
    for bad in [
      {old with hash := h+1}, {old with prior := p+1}, {old with lt := lt+1},
      {old with funds := funds+1}
    ] do
      if AccountPath.walk key bad es == some post then throw (IO.userError "accepted changed account")
    for bad in [
      {e with priorLT := e.priorLT+1}, {e with sent := funds+e.credit+1},
      {e with tx := {e.tx with account := key+1}}, {e with tx := {e.tx with lt := lt}}
    ] do
      if (AccountPath.walk key old (bad::es.tail)).isSome then throw (IO.userError "accepted invalid entry")
    unless AccountPath.walk key old es == some post do throw (IO.userError "terminal account")
    let final := txs.foldl Block.step (Block.empty 0)
    if final.code != 0 || final.fees != AccountPath.fees es then throw (IO.userError "account fees")
    IO.println s!"{funds'} {AccountPath.inputs es} {AccountPath.outputs es} {final.fees} {lt'}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing accounts")

def wires (xs : List Nat) : IO (List Settlement.Wire × List Nat) := do
  let n::body := xs | throw (IO.userError "message count")
  let mut fields := body
  let mut messages := []
  for _ in [:n] do
    let id::value::fee::tail := fields | throw (IO.userError "message amounts")
    messages := (⟨id,value,fee⟩ : Settlement.Wire) :: messages
    fields := tail
  return (messages.reverse,fields)

def settlementRecord (xs : List Nat) : IO Settlement.BlockCase := do
  let width::body := xs | throw (IO.userError "missing flow")
  let flow ← flowRecord (body.take width)
  if (evaluate flow.block).code != 0 then throw (IO.userError "invalid block")
  let (special,rest) ← wires (body.drop width)
  let n::tail := rest | throw (IO.userError "batch count")
  let mut fields := tail
  let mut batches := []
  for _ in [:n] do
    let key::h::p::lt::a::h'::p'::lt'::a'::more := fields | throw (IO.userError "endpoints")
    fields := more
    let mut postings := []
    for tx in flow.block.txs.filter (·.account == key) do
      let time::remaining := fields | throw (IO.userError "prior time")
      let (incoming,r) ← wires remaining
      let (outgoing,s) ← wires r
      postings := (⟨tx,time,incoming,outgoing⟩ : Settlement.Item) :: postings
      fields := s
    batches := (⟨key,⟨h,p,lt,a⟩,⟨h',p',lt',a'⟩,postings.reverse⟩ : Settlement.Batch) :: batches
  unless fields.isEmpty do throw (IO.userError "trailing batches")
  return ⟨flow,batches.reverse,special⟩

def settlements (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let b ← settlementRecord (← parse (← stdin.getLine))
    let gs := b.accounts
    unless Settlement.accepted b && Settlement.accepted {b with accounts := gs.reverse} do
      throw (IO.userError "invalid settlement")
    for bad in [
      {b with flow := {b.flow with forwarded := b.flow.forwarded+1}},
      {b with flow := {b.flow with old := {b.flow.old with accounts := b.flow.old.accounts+1}}},
      {b with flow := {b.flow with imported := 1}},
      {b with special := ⟨0,1,0⟩ :: b.special}
    ] do
      if Settlement.accepted bad then throw (IO.userError "changed settlement")
    if let g::rest := gs then
      if Settlement.accepted {b with accounts := rest} ||
          Settlement.accepted {b with accounts := g::gs} then
        throw (IO.userError "incomplete or duplicate account group")
    let left := b.flow.old.accounts - Settlement.before gs
    let right := b.flow.post.accounts - Settlement.after gs
    if left != right then throw (IO.userError "changed residual balance")
    IO.println s!"{left} {Settlement.before gs} {Settlement.after gs} {Settlement.paid (Settlement.items gs)}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing settlements")

def pathBits (width value : Nat) : IO Footprint.Key := do
  if width > 256 || value ≥ 2^width then throw (IO.userError "address width")
  return (List.range width).reverse.map value.testBit

def readChange (xs : List Nat) : IO (Footprint.Change × List Nat) := do
  let present::rest := xs | throw (IO.userError "leaf tag")
  let (old,tail) ← if present == 0 then pure (none,rest) else do
    let h::p::lt::a::more := rest | throw (IO.userError "old leaf")
    if present != 1 then throw (IO.userError "presence")
    pure (some (⟨h,p,lt,a⟩ : AccountPath.Cursor),more)
  let h::p::lt::a::more := tail | throw (IO.userError "new leaf")
  return ((old,⟨h,p,lt,a⟩),more)

def footprint (xs : List Nat) : IO (Footprint.Tree × Footprint.Rows) := do
  let n::rest := xs | throw (IO.userError "rows")
  let mut fields := rest
  let mut rows := []
  for _ in [:n] do
    let value::more := fields | throw (IO.userError "account")
    let (change,tail) ← readChange more
    rows := ((← pathBits 256 value),change)::rows
    fields := tail
  let m::body := fields | throw (IO.userError "tokens")
  fields := body
  let mut stack : List Footprint.Tree := []
  for _ in [:m] do
    match fields with
    | 0::a::x::b::y::tail =>
      stack := .opaqueNode ⟨a,x⟩ ⟨b,y⟩ :: stack
      fields := tail
    | 1::more =>
      let (change,tail) ← readChange more
      stack := .leaf change :: stack
      fields := tail
    | 2::tail =>
      let right::left::more := stack | throw (IO.userError "fork")
      stack := .fork left right :: more
      fields := tail
    | 3::width::value::tail =>
      let child::more := stack | throw (IO.userError "edge")
      stack := .edge (← pathBits width value) child :: more
      fields := tail
    | _ => throw (IO.userError "path instruction")
  let [tree] := stack | throw (IO.userError "account tree")
  unless fields.isEmpty do throw (IO.userError "trailing tokens")
  return (tree,rows.reverse)

def altered (depth : Bool) : Footprint.Tree → Footprint.Tree
  | .opaqueNode a b =>
    .opaqueNode a (if depth then {b with depth := b.depth+1} else {b with hash := b.hash+1})
  | .leaf d => .leaf d
  | .fork a b => .fork (altered depth a) (altered depth b)
  | .edge bits t => .edge bits (altered depth t)

def footprints (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let (tree,rows) ← footprint (← parse (← stdin.getLine))
    unless Footprint.accept tree rows do throw (IO.userError "account footprint")
    for depth in [true,false] do
      if Footprint.accept (altered depth tree) rows then throw (IO.userError "changed subtree")
    if let (bits,(old,post))::rest := rows then
      let bad := (bits,old,{post with funds := post.funds+1})
      for changed in [rest,bad::rest,rows++rows] do
        if Footprint.accept tree changed then throw (IO.userError "changed account set")
    IO.println s!"{(Footprint.keys tree).length} {(rows.filter (·.2.1.isNone)).length}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing footprints")

def hideAnchors : Rebind.Tree → Rebind.Tree
  | .anchor r => .anchor {r with depth := 1025}
  | .ordinary r o bs xs => .ordinary r o bs (xs.map hideAnchors)

def changePayload : Rebind.Tree → Rebind.Tree
  | .anchor r => .anchor {r with depth := 1025}
  | .ordinary r o bs xs => .ordinary r o (0::bs) xs

def checkRebuild (trees : Array Rebind.Tree) (table : StateRoots.Table) (prior : Option Rebind.Tree)
    (slots : StateRoots.Slots) (chain : List Candidate) (s : State)
    (i : Nat) (b : Candidate) (e : RootUpdate.Evidence) : IO Rebind.Tree := do
  let some p := trees[slots.previous]? | throw (IO.userError "previous state")
  let some a := trees[slots.old]? | throw (IO.userError "old state")
  let some t := trees[slots.post]? | throw (IO.userError "post state")
  if !b.first && prior != some p then throw (IO.userError "rebuilt predecessor")
  for (before,post) in [(changePayload a,t),(hideAnchors a,t),(a,hideAnchors t)] do
    if (Rebind.apply p before post).isSome ||
        decide (Rebind.commit p before post chain s i b e true ≠ s) then
      throw (IO.userError "changed update tree")
  let some next := Rebind.apply p a t | throw (IO.userError "unknown pruned branch")
  let result := Rebind.commit p a t chain s i b e true
  if result.q.done != i+1 || (Rebind.root next).hash != result.ledger.root ||
      decide (result ≠ StateRoots.submit table slots chain s i b e true) then
    throw (IO.userError "different state submission")
  return next

def readTable (stdin : IO.FS.Stream) (n : Nat) (trace : Bool) :
    IO (StateRoots.Table × Array Rebind.Tree) := do
  let mut table : StateRoots.Table := #[]
  let mut trees : Array Rebind.Tree := #[]
  for _ in [:n] do
    let h::depth::kind::odd::count::body ← parse (← stdin.getLine)
      | throw (IO.userError "state record")
    let c : Cells.Record := ⟨kind == 1,odd == 1,body.take count,body.drop count⟩
    let r : RootUpdate.Root := ⟨h,depth⟩
    if kind > 1 || odd > 1 || count > body.length || 2*count-odd > 255 || c.refs.length > 4 ||
        !c.payload.all (· < 256) || !Cells.Graph.complete c || !StateRoots.valid table c r then
      throw (IO.userError "state observation")
    let bad := if c.special then {c with payload := 0::c.payload.tail}
               else {c with refs := table.size::c.refs}
    if StateRoots.valid table c {r with depth := depth+1} || StateRoots.valid table bad r then
      throw (IO.userError "changed state record")
    -- The caller checks the exact preimage and runs SHA-256 on each ordinary row.
    unless trace do
      if c.special then IO.println "1"
      else IO.println (String.intercalate " " ((Cells.Admit.inputAt table c).2.map toString))
    let some children := c.refs.mapM fun j => trees[j]?
      | throw (IO.userError "missing child")
    let node := if c.special then Rebind.Tree.anchor r
                else Rebind.Tree.ordinary r c.odd c.payload children
    trees := trees.push node
    table := table.push (StateRoots.observed r)
  return (table,trees)


def stateFrames (stdin : IO.FS.Stream) (n : Nat) (path : String) : IO Unit := do
  let (_,trees) ← readTable stdin n true
  let raw ← IO.FS.readBinFile path
  let [count] ← parse (← stdin.getLine) | throw (IO.userError "proof count")
  let mut start := 0
  let mut widths := []
  for _ in [:count] do
    let size::idx::w::z::total::rest ← parse (← stdin.getLine)
      | throw (IO.userError "proof descriptor")
    let some t := trees[idx]? | throw (IO.userError "proof slot")
    if start + size > raw.size || w > 4 || z > 8 || total > size/2 then
      throw (IO.userError "proof bounds")
    let bytes := (raw.extract start (start+size)).data.toList.map UInt8.toNat
    start := start + size
    let mut rows := #[]
    let mut rest := rest
    for _ in [:total] do
      let j::level::length::more := rest | throw (IO.userError "state frame row")
      let some tree := trees[j]? | throw (IO.userError "state frame tree")
      if level > 1 || length > 4 || (more.take length).length != length then throw (IO.userError "state frame flags")
      rows := rows.push (⟨tree,level,more.take length⟩ : StateFrame.Row)
      rest := more.drop length
    unless rest.isEmpty do throw (IO.userError "state frame trailing rows")
    let p : StateFrame.Packet := ⟨w,z,rows⟩
    unless StateFrame.accept p t bytes do throw (IO.userError "frame mismatch")
    let some x := rows[0]? | throw (IO.userError "empty state")
    for bad in [{x with mask := 0},{x with refs := [1]},
        {x with refs := [total+1]},{x with tree := changePayload x.tree}] do
      if StateFrame.connects {p with rows := rows.setIfInBounds 0 bad} t then
        throw (IO.userError "changed stored graph")
    -- Exercise the direct parser at each observed width. The roundtrip
    -- theorem applies to all frames that passed the full byte comparison.
    unless widths.contains (w,z) do
      unless StateFrame.read p bytes == some ([0],StateFrame.body p t) do
        throw (IO.userError "stored read")
      if StateFrame.accept p t (0::bytes.tail) || StateFrame.accept p t bytes.tail then
        throw (IO.userError "changed stored bytes")
      widths := (w,z)::widths
    IO.println s!"{idx} {size} {rows.size}"
  unless widths.reverse == [(2,2),(2,3),(1,2)] do throw (IO.userError "frame widths")
  unless start == raw.size && (← stdin.getLine).isEmpty do throw (IO.userError "trailing frames")

def readImmediate (xs : List Nat) : IO (Nat × List Immediate.Entry × List Causal.Event) := do
  let size::count::fields := xs | throw (IO.userError "queue fields")
  let mut fields := fields
  let mut rev : List Immediate.Entry := []
  for _ in [:count] do
    let msg::src::dst::created::fee::rem::imp::total::depth::origin::lt::rest := fields
      | throw (IO.userError "immediate fields")
    rev := ⟨msg,src,dst,created,fee,rem,imp,total,depth,origin,lt⟩ :: rev
    fields := rest
  let (_,events) ← accountEvents fields
  let ds := rev.reverse
  return (size,ds,events)

def readWitnesses (stdin : IO.FS.Stream) (plan : History.Plan) :
    IO (Array Composition.Witness × List Nat) := do
  let [n] ← parse (← stdin.getLine) | throw (IO.userError "settlement count")
  unless n == plan.length do throw (IO.userError "incomplete composition")
  let mut witnesses := #[]
  for entry in plan do
    let cash ← settlementRecord (← parse (← stdin.getLine))
    let (size,ds,events) ← readImmediate (← parse (← stdin.getLine))
    let w : Composition.Witness := ⟨cash,events,ds,size⟩
    let prior := witnesses.back?.map (fun (v : Composition.Witness) => v.cash.flow.post)
    unless Composition.compatible entry.candidate w && Composition.linked prior w do
      throw (IO.userError s!"incompatible settlement {witnesses.size}")
    let wrong := {cash with flow := {cash.flow with forwarded := cash.flow.forwarded+1}}
    for bad in [{w with cash := wrong},{w with size := size+1}] do
      if Composition.compatible entry.candidate bad then throw (IO.userError "altered report")
    let other := {entry.candidate with post := entry.candidate.post+1}
    if Composition.compatible other w then throw (IO.userError "wrong post root")
    if !entry.candidate.first && Composition.linked none w then throw (IO.userError "unlinked balances")
    if let _::tail := events then
      if Composition.compatible entry.candidate {w with events := tail} then
        throw (IO.userError "incomplete events")
    for (note,j) in ds.zipIdx do
      -- Preserve all immediate fee equalities but disagree with the posted wire.
      let x := note.fee+1
      let edit := {note with fee := x, remaining := x, imported := x, collected := x}
      let bad := {w with descriptors := ds.set j edit}
      unless Immediate.accept events bad.descriptors size &&
          !Composition.compatible entry.candidate bad do
        throw (IO.userError "unbound forwarding fee")
    witnesses := witnesses.push w
  let codes ← parse (← stdin.getLine)
  unless codes.length == 26 && codes.all (fun c => 1 ≤ c && c ≤ 7) do
    throw (IO.userError "native refusal verdicts")
  return (witnesses,codes)

def requestAt (ws : Array Composition.Witness) (slots : Array (String × StoredTree.Slot))
    (i code : Nat) (durable : Bool) : IO Composition.Request := do
  let some w := ws[i]? | throw (IO.userError "report position")
  let some (_,post) := slots[i]? | throw (IO.userError "post proof")
  if w.cash.flow.block.first then return ⟨w,none,"",none,post.tree,code,durable⟩
  if i == 0 then throw (IO.userError "no initial state")
  let some parent := ws[i-1]? | throw (IO.userError "prior report")
  let some (wanted,slot) := slots[i-1]? | throw (IO.userError "prior frame")
  return ⟨w,some parent.cash.flow.post,wanted,some slot,post.tree,code,durable⟩

def history (stdin : IO.FS.Stream) (trees : Array Rebind.Tree)
    (rows : List (StateRoots.Slots × Candidate × RootUpdate.Evidence)) : IO Unit := do
  let mut entries := []
  for (slots,b,e) in rows do
    let some p := trees[slots.previous]? | throw (IO.userError "image previous")
    let some a := trees[slots.old]? | throw (IO.userError "image old")
    let some t := trees[slots.post]? | throw (IO.userError "image post")
    entries := (⟨b,e,p,a,t⟩ : History.Entry) :: entries
  let plan := entries.reverse
  let [count] ← parse (← stdin.getLine) | throw (IO.userError "stored table count")
  let (_,decoded) ← readTable stdin count true
  let mut slots : Array (String × StoredTree.Slot) := #[]
  for entry in plan do
    let [idx] ← parse (← stdin.getLine) | throw (IO.userError "stored tree index")
    let some tree := decoded[idx]? | throw (IO.userError "stored tree absent")
    let want := (← stdin.getLine).trimAscii.toString
    let actual := (← stdin.getLine).trimAscii.toString
    unless want == actual && !actual.isEmpty && History.build entry == some tree do
      throw (IO.userError "stored tree mismatch")
    slots := slots.push (want,⟨actual,tree⟩)
  let (ws,codes) ← readWitnesses stdin plan
  let mut ranRejects := false
  let mut s := History.empty 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let action ← parse line
    match action with
    | [0,i,d] =>
      if d > 1 then throw (IO.userError "tree durability")
      let some entry := plan[i]? | throw (IO.userError "image index")
      if !entry.candidate.first && i == s.store.q.done && d == 1 then
        let wrong := {s with tree := some (changePayload entry.previous)}
        if History.anchored wrong entry ||
            decide ((History.persist plan wrong i true).store ≠ wrong.store) then
          throw (IO.userError "wrong tree advanced")
      let req ← requestAt ws slots i 0 (d == 1)
      if !entry.candidate.first then
        let some (want,slot) := slots[i-1]? | throw (IO.userError "prior proof")
        if i == s.store.q.done && d == 1 then
          for bad in [none,some {slot with text := (slot.text.dropEnd 4).toString},
              some {slot with tree := changePayload slot.tree}] do
            let refused := StoredTree.submit s want bad plan i true
            if refused.tree != s.tree || decide (refused.store ≠ s.store) then
              throw (IO.userError "bad predecessor advanced")
      if i == s.store.q.done && d == 1 then
        let bad := {req with post := changePayload req.post}
        let wrong := Composition.submit plan s i bad
        if wrong.tree != s.tree || decide (wrong.store ≠ s.store) then
          throw (IO.userError "changed successor installed")
      s := Composition.handle plan s (.publish i req)
    | [1,i,m,d] =>
      if d > 1 then throw (IO.userError "claim durability")
      s := Composition.handle plan s (.claim i m (d == 1))
    | [2] =>
      let some (want,slot) := slots[s.store.q.done-1]? | throw (IO.userError "reopen slot")
      let some reopened := StoredTree.reopen want (some slot) plan 0 s.store.q.done
        s.store.q.box.claimed.length | throw (IO.userError "reopen failed")
      if reopened.tree != s.tree || decide (reopened.store ≠ s.store) then
        throw (IO.userError "tree restoration")
      s := reopened
    | _ => throw (IO.userError "history action")
    let q := s.store.q.box
    let some tree := s.tree | throw (IO.userError "missing image")
    let node := Rebind.root tree
    if s.store.ledger.root != node.hash then throw (IO.userError "image hash")
    let header := [node.hash,node.depth,s.store.q.done,s.store.ledger.fees,
      s.store.ledger.applied.length,q.published.length,q.claimed.length]
    let fields := header ++ s.store.ledger.applied ++ q.claimed ++ q.pending
    IO.println (String.intercalate " " (fields.map toString))
    if action == [2] && !ranRejects && s.store.q.done == 226 && s.store.q.box.claimed.length == 14 then
      for code in codes do
        let req ← requestAt ws slots s.store.q.done code true
        let result := Composition.handle plan s (.publish s.store.q.done req)
        if result.tree != s.tree || decide (result.store ≠ s.store) then
          throw (IO.userError "refusal mutated state")
        let q := result.store.q.box
        let fields := [code,(Rebind.root tree).hash,result.store.q.done,
          result.store.ledger.fees,result.store.ledger.applied.length,q.published.length,
          q.claimed.length] ++ result.store.ledger.applied ++ q.claimed ++ q.pending
        IO.println ("deny " ++ String.intercalate " " (fields.map toString))
      ranRejects := true
  unless ranRejects do throw (IO.userError "missing refusal cut")

def stateRoots (stdin : IO.FS.Stream) (n : Nat) (trace : Bool) : IO Unit := do
  let (table,trees) ← readTable stdin n trace
  let [count] ← parse (← stdin.getLine) | throw (IO.userError "update count")
  let mut cases := []
  for _ in [:count] do
    let a::b::c::fields ← parse (← stdin.getLine) | throw (IO.userError "state slots")
    let slots : StateRoots.Slots := ⟨a,b,c⟩
    cases := (slots,← witness fields) :: cases
  if trace then return ← history stdin trees cases.reverse
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing state rows")
  let rows := cases.reverse
  let chain := rows.map (·.2.1)
  let mut s := initial 0
  let mut prior := none
  for ((slots,b,e),i) in rows.zipIdx do
    for bad in [{slots with previous := n},{slots with old := n},{slots with post := n}] do
      if StateRoots.linked table bad e || decide (StateRoots.submit table bad chain s i b e true ≠ s) then
        throw (IO.userError "changed state slots")
    prior := some (← checkRebuild trees table prior slots chain s i b e)
    s := StateRoots.submit table slots chain s i b e true
    IO.println s!"{s.q.done} {s.ledger.root}"

def pairs (n : Nat) (fields : List Nat) : IO (List RootUpdate.Root × List Nat) := do
  let mut items := []
  let mut rest := fields
  for _ in [:n] do
    let a::b::tail := rest | throw (IO.userError "missing pair")
    if a >= 256^32 || b > 1024 then throw (IO.userError "pair width")
    items := (⟨a,b⟩ : RootUpdate.Root) :: items
    rest := tail
  return (items.reverse,rest)

def refusal (fields : List Nat) : IO Refusal.Input := do
  let n::body := fields | throw (IO.userError "old count")
  let (known,k::tail) ← pairs n body | throw (IO.userError "new count")
  let (needed,p::a::mode::u::v::h::time::start::count::events) ← pairs k tail
    | throw (IO.userError "refusal header")
  if mode > 2 || h > 1 then throw (IO.userError "master context")
  let mut txs := []
  let mut rest := events
  for _ in [:count] do
    let visible::now::lt::x::y::more := rest | throw (IO.userError "missing transaction")
    if visible > 1 then throw (IO.userError "account visibility")
    txs := (⟨visible==1,now,lt,x,y⟩ : Refusal.Transaction) :: txs
    rest := more
  unless rest.isEmpty do throw (IO.userError "extra transaction")
  return ⟨known,needed,p,a,mode,u,v,h==1,time,start,txs.reverse⟩

def refusals (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let x ← refusal (← parse (← stdin.getLine))
    let t : Refusal.Transaction := ⟨true,x.timestamp,x.start,0,1⟩
    let y := {x with known := x.known++x.needed, previous := x.before, master := 0, history := true, transactions := []}
    for (bad,code) in [
      ({y with known := [], needed := [⟨0,0⟩],previous := x.before+1},1),
      ({y with previous := x.before+1,master := 1},2),
      ({y with transactions := [t]},3),
      ({y with transactions := [{t with timestamp := x.timestamp+1}]},4),
      ({y with history := false,transactions := [t]},5),
      ({y with master := 2,declared := 1,actual := 0,history := false},6),
      ({y with transactions := [{t with available := false}]},7),
      ({y with master := 1},6)
    ] do
      if Refusal.reason bad != code then throw (IO.userError "refusal precedence")
    IO.println s!"{Refusal.reason x} {(Refusal.missing x).length}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing refusals")

def leaseAction (tag : Nat) : Lease.Action :=
  if tag == 54 then .reopen else
  let op := match tag/18 with | 0 => Lease.Op.allocate | 1 => .custody | _ => .release
  let result := match (tag/2)%3 with | 0 => Recovery.Close.Result.ok | 1 => .missed | _ => .stored
  .write ⟨op,(tag/6)%3,tag%2 == 1,result⟩

def leaseSlot : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def leases (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let high::slots::blocked::tags ← parse (← stdin.getLine)
      | throw (IO.userError "lease fields")
    unless high ≤ 2 && slots < 3^high && blocked ≤ 1 && !tags.isEmpty && tags.all (· ≤ 54) do
      throw (IO.userError "lease range")
    let owner := fun i => match (slots / 3^i)%3 with
      | 0 => none | 1 => some false | _ => some true
    let mut s : Lease.State := ⟨⟨high,owner⟩,blocked == 1⟩
    for tag in tags do
      let a := leaseAction tag
      let e := Lease.event s a
      let flags := e.linked.toNat + 2 * e.durable.toNat
      let enabled := match a with
        | .reopen => false
        | .write q => Lease.enabled 2 s q
      s := Lease.step 2 s a
      let slots := leaseSlot (s.disk.owner 0) + 3 * leaseSlot (s.disk.owner 1)
      IO.println s!"{e.pos} {flags} {enabled.toNat} {s.disk.high} {slots} {s.blocked.toNat}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing leases")

def cleanupAction (tag : Nat) : Cleanup.Action :=
  if tag == 48 then .reopen
  else if tag ≥ 36 then .sync ((tag-36)/2) (tag%2 == 1)
  else
    let result := match (tag/2)%3 with | 0 => Recovery.Close.Result.ok | 1 => .missed | _ => .stored
    .write ⟨tag/6,tag%2 == 1,result⟩

def cleanupGate : Cleanup.Gate → Nat
  | .ready => 0
  | .poisoned => 1
  | .confirm p => 2+p

instance (s : Cleanup.State) : Decidable (Cleanup.valid s) := by
  unfold Cleanup.valid
  cases e : s.gate <;> exact inferInstance

def cleanup (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let p::g::tags ← parse (← stdin.getLine)
      | throw (IO.userError "cleanup fields")
    let gate := match g with | 0 => Cleanup.Gate.ready | 1 => .poisoned | _ => .confirm (g-2)
    let mut s : Cleanup.State := ⟨p,gate⟩
    unless decide (Cleanup.valid s) && !tags.isEmpty && tags.all (· ≤ 48) do throw (IO.userError "cleanup range")
    for tag in tags do
      let a := cleanupAction tag
      let e := Cleanup.event s a
      let flags := e.linked.toNat + 2 * e.durable.toNat
      s := Cleanup.step s a
      let record := match Cleanup.journal s with
        | .pending => 0 | .deleting => 1 | .deleted => 2 | .releasing => 3
      let mask := (Cleanup.directory s).toNat + 2 * (Cleanup.close s).toNat +
        4 * (Cleanup.custody s).toNat + 8 * (Cleanup.finished s).toNat
      IO.println s!"{e.pos} {flags} {s.pos} {cleanupGate s.gate} {record} {mask}"
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing cleanup")

def outbound (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let [size,pending,hard,old,known,next,after,limit,seen,own,dest,removed,tag] ← parse (← stdin.getLine)
      | throw (IO.userError "outbound fields")
    unless [known,seen,own,dest,removed].all (· ≤ 1) && [12,13,4,7].contains tag &&
        [size,pending,hard,old,next,after,limit].all (· < 2^64) do
      throw (IO.userError "outbound range")
    let c : Outbound.Counts := ⟨size,pending,hard,old,known == 1,next,after,limit⟩
    let r : Outbound.Route := ⟨seen == 1,own == 1,dest == 1⟩
    let flags := [Outbound.full c,Outbound.excess c,Outbound.progress c,Outbound.hold c r,
                  Outbound.cleanup (removed == 1) tag]
    IO.println (String.intercalate " " (flags.map (fun b => toString b.toNat)))
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing outbound")

def transit (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let size::pending::hard::tags ← parse (← stdin.getLine)
      | throw (IO.userError "transit fields")
    unless tags.length ≤ 4 && tags.all (· ≤ 7) do throw (IO.userError "transit route")
    let rs : List Outbound.Route := tags.map fun t => ⟨t%2 == 1,(t/2)%2 == 1,t/4 == 1⟩
    let c : Outbound.Counts := ⟨size,pending,hard,0,false,0,0,0⟩
    let events := Outbound.events c 0 rs
    let mut fields := [Outbound.take c rs,(Outbound.applyPrefix c rs).size]
    for e in events do
      fields := fields ++ [e.pos,e.linked.toNat + 2 * e.durable.toNat]
    IO.println (String.intercalate " " (fields.map toString))
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing transit")

def immediate (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let (size,ds,events) ← readImmediate (← parse (← stdin.getLine))
    unless Immediate.accept events ds size do throw (IO.userError "immediate import")
    if Immediate.accept events ds (size+1) then throw (IO.userError "queue size")
    for (e,i) in ds.zipIdx do
      for edit in [
        {e with key := 0}, {e with sender := 0}, {e with recipient := 0},
        {e with created := e.created + 1}, {e with fee := e.fee + 1},
        {e with remaining := e.remaining + 1}, {e with imported := e.imported + 1},
        {e with collected := e.collected + 1}, {e with depth := e.depth + 1},
        {e with origin := e.origin + 1}, {e with started := e.started + 1}
      ] do
        if Immediate.accept events (ds.set i edit) size then throw (IO.userError "changed import")
      if Immediate.accept events (ds.eraseIdx i) size || Immediate.accept events (e::ds) size then
        throw (IO.userError "changed export list")
    let counts := [0,1,2].map fun k => (ds.filter fun e => e.depth == k).length
    let result := ds.length :: (ds.map Immediate.Entry.collected).sum :: counts
    IO.println (String.intercalate " " (result.map toString))
  unless (← stdin.getLine).isEmpty do throw (IO.userError "trailing import")

def queueRows (args : List Nat) : IO (QueueDelta.Queue × List Nat) := do
  let size::low::rest := args | throw (IO.userError "queue header")
  let mut rows := []
  let mut rest := rest
  for _ in [:size] do
    let route::msg::env::created::enqueued::tail := rest | throw (IO.userError "queue fields")
    rows := (⟨route,msg,env,created,enqueued⟩ : QueueDelta.Item) :: rows
    rest := tail
  return (⟨size,low,rows.reverse⟩,rest)

def queueEdits (q : QueueDelta.Queue) (stop : Nat) : List QueueDelta.Queue := Id.run do
  let mut bad := [{q with count := q.count+1},{q with minimum := q.minimum+1}]
  if q.rows.length > 1 then bad := {q with rows := q.rows.reverse} :: bad
  for (i,k) in q.rows.zipIdx do
    for changed in [{i with msg := 0},{i with envelope := 0},{i with stored := stop}] do
      bad := {q with rows := q.rows.set k changed} :: bad
  return bad

def readDelivery (stdin : IO.FS.Stream) (x : QueueDelta.Change) : IO (List Delivery.Receipt) := do
  let [k] ← parse (← stdin.getLine) | throw (IO.userError "delivery count")
  let mut rs := []
  for _ in [:k] do
    let [msg,tag,whenLt,cur,dest,env,wc,base,span,shard,mc,header,lt,hash,bound,stop] ←
      parse (← stdin.getLine) | throw (IO.userError "delivery fields")
    let c : Delivery.Cursor := ⟨cur,dest,env,wc,base,span,shard,mc,header,lt,hash,bound,stop⟩
    rs := (⟨msg,tag,whenLt,c⟩ : Delivery.Receipt) :: rs
  let reports := rs.reverse
  unless Delivery.certified x reports do throw (IO.userError "neighbor cutoff")
  for (r,j) in reports.zipIdx do
    let c := r.cursor
    let some i := x.prior.rows.find? (fun i => i.msg == r.msg) | throw (IO.userError "dequeue identity")
    unless c.lastLt == i.emitted && c.lastHash == i.msg && i.msg > 0 &&
        !decide (Delivery.inside c c.current) do throw (IO.userError "delivery scope")
    let altered := [{r with tag := 0},{r with msg := r.msg+1},{r with claimed := r.claimed+1}]
    let changed := [{c with dest := c.dest+1},{c with envelope := c.envelope+1},
      {c with master := c.master+1},{c with sourceMaster := c.sourceMaster+1},
      {c with chain := c.chain+1},{c with shard := c.shard+1},{c with lastLt := c.lastLt-1},
      {c with lastHash := c.lastHash-1},{c with sourceEnd := i.stored},
      {c with neighborEnd := c.neighborEnd+1},{c with span := 0}]
    if Delivery.certified x (reports.eraseIdx j) || Delivery.certified x (r::reports) then
      throw (IO.userError "receipt inventory")
    for edit in altered ++ changed.map (fun v => {r with cursor := v}) do
      if Delivery.certified x (reports.set j edit) then throw (IO.userError "changed delivery")
    for good in [{c with lastLt := c.lastLt+1,lastHash := 0},{c with lastHash := c.lastHash+1},
        {c with sourceEnd := i.stored+1},{c with current := c.dest,sourceEnd := 0}] do
      unless Delivery.certified x (reports.set j {r with cursor := good}) do
        throw (IO.userError "cursor boundary")
  return reports


def readRelays (stdin : IO.FS.Stream) (plan : List QueueDelta.Snapshot)
    (deliveries : Array (List Delivery.Receipt)) : IO Unit := do
  let [n] ← parse (← stdin.getLine) | throw (IO.userError "relay count")
  unless n == 2 do throw (IO.userError "relay coverage")
  for _ in [:n] do
    let [i,j,k,l,e,g,h,t,m,u,v,via,dest,emitted,sent,received,amount,original,initial,remaining,
        offered,imported,exported,delivered,transit,collected,fraction] ←
      parse (← stdin.getLine) | throw (IO.userError "relay fields")
    let some a := plan[i]? | throw (IO.userError "source block")
    let some b := plan[j]? | throw (IO.userError "transit block")
    let some f := plan[k]? | throw (IO.userError "final block")
    let some d := plan[l]? | throw (IO.userError "dequeue block")
    unless [a,b,f,d].map QueueDelta.Snapshot.blockId == [e,g,h,t] &&
        decide [i,j,k,l].Nodup do throw (IO.userError "relay block identity")
    let some [p] := deliveries[l]? | throw (IO.userError "missing receipt")
    let r : Delivery.Relay := ⟨m,u,v,via,dest,emitted,sent,received,amount,original,initial,
      remaining,offered,imported,exported,delivered,transit,collected,fraction⟩
    let valid := fun report => Delivery.relay report a.change b.change f.change d.change p
    unless valid r do throw (IO.userError "relay binding")
    let bad := [{r with msg := m+1},{r with first := u+1},{r with second := v+1},
      {r with via := via+1},{r with dest := dest+1},{r with emitted := emitted+1},
      {r with sent := emitted},{r with received := f.change.stop},{r with amount := amount+1},
      {r with original := original+1},{r with initial := initial+1},{r with remaining := remaining+1},
      {r with offered := offered+1},{r with imported := imported+1},{r with exported := exported+1},
      {r with delivered := delivered+1},{r with transit := transit+1},
      {r with collected := collected+1},{r with fraction := 0},{r with fraction := 2^16}]
    if bad.any valid then throw (IO.userError "altered relay")
    IO.println s!"{m} {transit} {collected} {amount} {bad.length}"

def queueDelta (stdin : IO.FS.Stream) (n : Nat) : IO Unit := do
  let mut deliveries := #[]
  let mut rev : List QueueDelta.Snapshot := []
  for _ in [:n] do
    let id::prior::post::start::stop::fields ← parse (← stdin.getLine)
      | throw (IO.userError "queue candidate")
    let (a,rest) ← queueRows fields
    let (b,rest) ← queueRows rest
    let k::rest := rest | throw (IO.userError "descriptor count")
    let mut rest := rest
    let mut notes := []
    for _ in [:k] do
      let msg::tag::env::old::route::tail := rest | throw (IO.userError "queue descriptor")
      notes := (⟨msg,tag,env,old,route⟩ : QueueDelta.Note) :: notes
      rest := tail
    let x : QueueDelta.Change := ⟨start,stop,a,b,notes.reverse⟩
    unless rest.isEmpty && QueueDelta.accept x do throw (IO.userError "queue change")
    let mut bad := [{x with stop := start}]
    for q in queueEdits a stop do bad := {x with prior := q} :: bad
    for q in queueEdits b stop do bad := {x with post := q} :: bad
    for (d,i) in x.notes.zipIdx do
      bad := {x with notes := x.notes.eraseIdx i} :: {x with notes := d::x.notes} :: bad
      let mut edits := [{d with tag := 0},{d with envelope := 0},{d with msg := 0}]
      if d.tag == 13 then edits := {d with destination := d.destination+1} :: edits
      if d.tag == 7 then edits := {d with previous := 0} :: edits
      for e in edits do bad := {x with notes := x.notes.set i e} :: bad
    if bad.any QueueDelta.accept then throw (IO.userError "changed queue accepted")
    deliveries := deliveries.push (← readDelivery stdin x)
    rev := ⟨id,prior,post,x⟩ :: rev
    IO.println s!"{(QueueDelta.out x).length} {(QueueDelta.ins x).length} {bad.length}"
  let plan := rev.reverse
  unless decide (plan.map QueueDelta.Snapshot.blockId).Nodup do throw (IO.userError "duplicate block")
  unless (deliveries.toList.map List.length).sum == 7 do throw (IO.userError "dequeue coverage")
  readRelays stdin plan deliveries
  let [count] ← parse (← stdin.getLine) | throw (IO.userError "attempt count")
  let mut ops := []
  let mut cursor := 0
  for _ in [:count] do
    let [pos,flags,id] ← parse (← stdin.getLine) | throw (IO.userError "queue attempt")
    let some entry := plan[pos]? | throw (IO.userError "queue position")
    if flags > 3 then throw (IO.userError "queue flags")
    let op : QueueDelta.Attempt := ⟨pos,{entry with blockId := id},flags%2 == 1,flags ≥ 2⟩
    let some rs := deliveries[pos]? | throw (IO.userError "delivery index")
    let op := Delivery.authorize op rs
    let e := QueueDelta.event plan op
    let slot := Recovery.emit n cursor e
    cursor := QueueDelta.advance plan op cursor
    ops := op :: ops
    IO.println s!"{cursor} {slot}"
  unless QueueDelta.receipts plan ops.reverse 0 == plan && cursor == n && (← stdin.getLine).isEmpty do
    throw (IO.userError "queue trace")

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let [n] ← parse (← stdin.getLine) | throw (IO.userError "size")
  if args == ["queue-delta"] then return ← queueDelta stdin n
  if args == ["immediate"] then return ← immediate stdin n
  if args == ["causal"] then return ← causal stdin n
  if args == ["refunds"] then return ← refunds stdin n
  if args == ["accounts"] then return ← accounts stdin n
  if args == ["settlements"] then return ← settlements stdin n
  if args == ["footprints"] then return ← footprints stdin n
  if args == ["state-roots"] then return ← stateRoots stdin n false
  if args == ["refusals"] then return ← refusals stdin n
  if args == ["leases"] then return ← leases stdin n
  if args == ["cleanup"] then return ← cleanup stdin n
  if args == ["outbound"] then return ← outbound stdin n
  if args == ["transit"] then return ← transit stdin n
  if let ["state-frames",path] := args then return ← stateFrames stdin n path
  if args == ["history"] then return ← stateRoots stdin n true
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
