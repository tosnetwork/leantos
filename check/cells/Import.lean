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
    let source := (Import.walk cs rs).order.zipIdx
    let memo := Early.run cs rs (Reindex.slot t ∘ Reindex.slot source)
    unless memo.order = List.range ds.length do throw (IO.userError "early order")
    let zero := fun i => weights i == 0
    let ranked := (Visit.run ds ss zero).order.zipIdx
    let pair := Visit.reorder ds ss zero
    let flags := Cache.table 1 pair.1 pair.2
    for i in memo.order do
      let some value := flags[Reindex.slot ranked i]? | throw (IO.userError "rank")
      unless ((value % 2 == 1) == memo.hits.contains i) do throw (IO.userError "cache")
    let some first := Fixed.replay (.basic false) false 1 1 raw (.basic false) false
      | throw (IO.userError "normalize")
    let some second := Fixed.replay (.basic false) false 1 1 first (.basic false) false
      | throw (IO.userError "repeat")
    let some cached := Fixed.replay (.basic false) false 1 1 first .cache true
      | throw (IO.userError "cache index")
    let some back := Fixed.replay .cache true 1 1 cached (.basic false) false
      | throw (IO.userError "cache return")
    unless dst = first && first = second && second = back do throw (IO.userError "fixed point")
    let output := imported ++ [256] ++ dst ++ [256] ++ memo.hits ++ [256] ++ flags ++ [256] ++ cached
    IO.println (String.intercalate " " (output.map toString))
