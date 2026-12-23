import Machine

open Machine.RefFlow

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (index::g::w::payload) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "reference syntax")
    let code := payload.take w
    let ks := payload.drop w
    if g > 800 || w > 14 || code.length != w || ks.length > 4 ||
        !ks.all (fun k => k == 1 || k == 2) then
      throw (IO.userError "reference domain")
    let some (sites,last) := decode 4 code ks
      | throw (IO.userError "reference decoding")
    unless code == wire sites last && ks == cells sites last do
      throw (IO.userError "reference roundtrip")
    let ops := sequence sites last
    let selected := sites.filterMap choose ++ tailRefs last
    let bill := 26*sites.length + 18*(sites.filter conditional).length +
      48*(sites.filterMap choose).length + endFee last + 75*selected.eraseDups.length
    unless bill == (schedule [] ops).sum do throw (IO.userError "reference cost")
    let (status,used,out) := play g [] ops []
    IO.println (String.intercalate " " ((index::status::used::out).map toString))
