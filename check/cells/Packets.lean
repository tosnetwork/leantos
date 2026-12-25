import Cells

open Cells.Envelope

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "packet fields")
    unless xs.all (· < 256) do throw (IO.userError "packet octets")
    let result := match openWith inflate xs with
      | none => [0]
      | some (.baseline body) => 1::body
      | some (.improved (rs,n,t)) => 2::rs.length::(rs ++ n::t)
    IO.println (String.intercalate " " (result.map toString))
