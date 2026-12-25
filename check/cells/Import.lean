import Cells
open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some raw := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "import fields")
    let some (rs,cs) := Wide.unpack raw | throw (IO.userError "plain input")
    unless cs.length = 10 && Reindex.plain cs do throw (IO.userError "import domain")
    let (ps,es) := Import.post cs rs
    let (t,ds) := Import.prepare es
    let ss := ps.map (Reindex.slot t)
    unless Reindex.verify cs es rs ps (Import.walk cs rs).order.zipIdx &&
        Reindex.verify es ds ps ss t && ds.Nodup do
      throw (IO.userError "import certificate")
    let (_,_,weights) := Weight.stages ds
    let dst := Visit.encode ds ss (fun i => weights i == 0) (.basic false) false
    let imported := Frames.write (.basic false) false 1 1 ss ds
    IO.println (String.intercalate " " ((imported ++ 256 :: dst).map toString))
