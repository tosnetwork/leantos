import Cells
open Cells

def main : IO Unit := do
  -- Equal but distinct reachable rows must survive. The final row is dead.
  let leaf : Record := ⟨false,false,[7],[]⟩
  let table := [⟨false,false,[8],[2,1,1]⟩,leaf,leaf,leaf]
  let roots := [0,0]
  let zero := fun (_ : Nat) => false
  let order := (Visit.run table roots zero).order
  let (ss,ds) := Visit.reorder table roots zero
  unless order = [0,2,1] && ss = roots && ds = [⟨false,false,[8],[1,2,2]⟩,leaf,leaf] &&
      Reindex.verify table ds roots ss order.zipIdx do throw (IO.userError "dead row")
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (mask::raw) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "visit input")
    let some (rs,cs) := Wide.unpack raw | throw (IO.userError "table")
    unless cs.length = 7 && mask < 128 && Reindex.plain cs do throw (IO.userError "domain")
    let zero := fun i => mask.testBit i
    let xs := (Visit.run cs rs zero).order
    let (ss,ds) := Visit.reorder cs rs zero
    unless Reindex.verify cs ds rs ss xs.zipIdx && xs.length = 7 && xs.Nodup do
      throw (IO.userError "visit certificate")
    let dst := Visit.encode cs rs zero (.basic false) false
    unless Wide.unpack dst = some (ss,ds) && dst.length = raw.length do
      throw (IO.userError "visit output")
    let result := ss ++ ds.flatMap (fun c => c.payload ++ c.refs.length :: c.refs)
    IO.println (String.intercalate " " (result.map toString))
