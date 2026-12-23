import Cells

open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (a::b::hashes) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "fixture")
    let digest := hashes.take 32
    let raw := hashes.drop 32
    let _::_::_::_::flags::z::_ := raw | throw (IO.userError "header")
    unless digest.length == 32 && hashes.all (· < 256) do throw (IO.userError "bytes")
    let hash := fun key => if key == [0,4,a,b] then digest else []
    let idx := flags.testBit 7
    let crc := flags.testBit 6
    let cache := flags.testBit 5
    let w := flags%8
    let mut answer := [(Boundary.declared idx crc w z raw).getD 0]
    for k in [Boundary.Reader.memory,.stream,.storage] do
      match Boundary.load hash 1024 k idx crc cache w z raw with
      | none => answer := answer ++ [0]
      | some roots =>
        unless roots == [(0,[(0,digest)])] do throw (IO.userError "ordered observations")
        answer := answer ++ [1]
    IO.println (String.intercalate " " (answer.map toString))
