import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,k,q,i,g,l,t,x,y] := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
      | throw (IO.userError "arithmetic input")
    let cost : Nat := 18 + 8*q.toNat + if k = 6 ∨ k = 7 ∨ k = 10 ∨ k = 11 ∨ k = 20 ∨ k = 21 ∨ k ≥ 40 ∨ (32 ≤ k ∧ k ≤ 35) then 8 else 0
    let extra : Nat := if l = 2 then (if t = 2 then 52 else 44) else if t = 2 then 26 else 0
    let trial := (if k ≥ 48 then Extrema.step else if k ≥ 24 ∧ k < 40 then Comparison.step else if k ≥ 16 then Bits.step else if k ≥ 10 then Shift.step else Arithmetic.step) k.toNat i.toNat l.toNat t.toNat x y (q == 1)
    let (code,used,value) := Literal.run cost (g.toNat-extra) trial
    let result := value.map toString |>.getD "NaN"
    let second := if k = 50 ∧ code = 0 then
        let v := (Extrema.step 49 0 l.toNat t.toNat x y (q == 1)).2
        " " ++ (v.map toString |>.getD "NaN")
      else ""
    IO.println s!"{key} {code} {used+extra} {result}{second}"
