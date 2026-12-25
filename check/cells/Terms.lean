import Cells
open Cells

def parse (raw : List Nat) : IO (List Nat × List Record) := do
  let some (rs,cs) := Frames.read (.basic false) false 1 1 raw
    | throw (IO.userError "plain graph")
  unless cs.length = 5 && Reindex.plain cs && Graph.rooted rs cs do
    throw (IO.userError "forest domain")
  return (rs,cs)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some nums := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "forest fields")
    let yes::n::raw := nums | throw (IO.userError "forest pair")
    let (rs,cs) ← parse (raw.take n)
    let (ss,ds) ← parse (raw.drop n)
    let equal := Forest.roots cs rs == Forest.roots ds ss
    unless equal = (yes == 1) do throw (IO.userError "forest equality")
    if equal && (Reindex.accepts (raw.take n) (raw.drop n) ||
                  Reindex.accepts (raw.drop n) (raw.take n)) then
      throw (IO.userError "expected crossed sharing")
    let left := Fixed.fast cs rs (.basic false) false
    let right := Fixed.fast ds ss (.basic false) false
    unless equal = (left == right) do throw (IO.userError "canonical equality")
    if equal then
      IO.println (String.intercalate " " (left.map toString))
    else
      IO.println "different"
