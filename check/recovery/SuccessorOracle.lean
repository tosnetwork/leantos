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

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let [n] ← parse (← stdin.getLine) | throw (IO.userError "size")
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
