import Machine

open Machine.ArgFlow

def projection (kind n : Nat) (codes : List Nat) : IO Plan := do
  let xs := Machine.CatchFlow.stack n
  if kind = 0 then
    if codes.length > 4 then throw (IO.userError "inline call depth")
    let steps := codes.map (fun x => Step.mk (x/16) (x%16))
    let out := chain steps xs
    unless law steps n == (if out.1 == 0 then some out.2.2.length else none) do
      throw (IO.userError "call sequence shape")
    return out
  unless kind == 1 && codes.dropLast.all (· % 16 == 15) do
    throw (IO.userError "open closure demand")
  let sizes := codes.map (· / 16)
  let r := codes.getLast! % 16
  let out := Machine.ClosureFlow.program sizes (if r = 15 then 256 else r) xs
  unless (out.1 == 0) == decide (sizes.sum + (if r = 15 then 0 else r) ≤ n) do
    throw (IO.userError "capture size")
  return out

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (index::kind::n::g::codes) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "call sequence")
    if n > 255 || g > 800 || codes.length < 2 || codes.length > 5 || !codes.all (· < 256) then
      throw (IO.userError "call sequence bounds")
    let (status,used,out) := measure g (← projection kind n codes)
    IO.println (String.intercalate " " ((index::status::used::out).map toString))
