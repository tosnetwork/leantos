import Cells
open Cells

def boundaries : IO Unit := do
  for crc in [false,true] do
    for n in [125,126] do
      let cs : List Record := [⟨false,false,List.replicate n 7,[]⟩]
      let rs := [0,0]
      let src := Frames.write .cache crc 1 1 rs cs
      let wide := Frames.write .cache crc 1 2 rs cs
      let expected := if n = 125 then some (rs,cs) else none
      unless Frames.read .cache crc 1 1 src = expected &&
          Frames.read .cache crc 1 2 wide = some (rs,cs) do throw (IO.userError "cache edge")

def main : IO Unit := do
  boundaries
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (m::fields) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "frame pair")
    let left := fields.takeWhile (· != 256)
    let target := fields.drop (left.length+1)
    let k : Frames.Kind := if m ≥ 16 then .cache else .basic (m%2 == 1)
    let crc := m/2%2 == 1
    let w := (left[4]?.getD 0)%8
    let z := left[5]?.getD 0
    unless [0,1,2,3,17,19].contains m && 0 < w && w ≤ 4 && 0 < z && z ≤ 8 &&
        fields.length ≤ 1024 && (left ++ target).all (· < 256) do throw (IO.userError "domain")
    let some out := Frames.convert k crc w z left target | IO.println "256"; continue
    let some (ss,ds) := Wide.unpack target | throw (IO.userError "proposal")
    let normal := Width.encode k crc ss ds
    unless Width.selected k ss ds = (1,1) do throw (IO.userError "chosen widths")
    let some values := Frames.approved k crc w z 1024 id left | throw (IO.userError "input")
    unless Frames.read k crc w z out = some (ss,ds) && out.length ≤ left.length &&
        Frames.read k crc 1 1 normal = some (ss,ds) && normal.length ≤ out.length &&
        Frames.approved k crc w z 1024 id out = some values &&
        Frames.approved k crc 1 1 1024 id normal = some values do throw (IO.userError "transfer")
    IO.println (String.intercalate " " ((out ++ 256 :: normal).map toString))
