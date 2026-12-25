import Cells
open Cells.Window

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (base::lens) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "span sizes")
    unless lens.all (fun n => 2 ≤ n && n ≤ 282) do throw (IO.userError "span limit")
    let total := lens.sum
    let table := ends 0 lens
    unless check total false 0 lens [] == some table &&
        check total true 0 lens table == some table &&
        (check (total-1) false 0 lens []).isNone &&
        (check (total+1) true 0 lens table).isNone &&
        (check total true 0 lens table.tail).isNone &&
        (check total true 0 lens (table.map (·+1))).isNone do
      throw (IO.userError "preflight ends")
    let mut ranges := []
    let mut cursor := base
    for n in lens do
      ranges := (⟨cursor,cursor+n⟩ : Span) :: ranges
      cursor := cursor+n
    let mut win : Span := ⟨0,0⟩
    for s in ranges do
      win := advance base 65536 s win
      let localSpan := s.localize win
      IO.println s!"{s.start} {s.stop} {win.start} {win.stop} {localSpan.start} {localSpan.stop}"
