import Cells
import Std.Data.HashMap

open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (n::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "digest table")
    let mut rest := xs
    let mut pairs := []
    for _ in [:n] do
      let width::tail := rest | throw (IO.userError "key")
      unless tail.length ≥ width+32 do throw (IO.userError "pair")
      pairs := (tail.take width,(tail.drop width).take 32)::pairs
      rest := tail.drop (width+32)
    let table := Std.HashMap.ofList pairs
    let hash := fun key => table.getD key []
    unless pairs.all (fun p => hash p.1 == p.2) && rest.all (· < 256) do
      throw (IO.userError "table or bytes")
    let _::_::_::_::flags::z::_ := rest | throw (IO.userError "header")
    let idx := flags.testBit 7
    let crc := flags.testBit 6
    let cache := flags.testBit 5
    let w := flags%8
    let some (rs,items) := Layered.parse idx crc cache w z rest | throw (IO.userError "parse")
    let some roots := Layered.load hash false 1024 idx crc cache w z rest
      | throw (IO.userError "input graph")
    let (ss,other) := Normal.fast items rs
    let a := Normal.width ss other
    let b := Normal.offset cache ss other
    let raw := Normal.emit idx crc cache ss other
    let some out := Layered.load hash true 1024 idx crc cache a b raw
      | throw (IO.userError "output graph")
    unless out == roots && Normal.fastBytes idx crc cache other ss == raw &&
        Normal.fastBytes idx crc cache items rs == raw do
      throw (IO.userError "normalization")
    let observations := roots.flatMap fun r => Special.table r.2
    IO.println (String.intercalate " " ((observations ++ raw).map toString))
