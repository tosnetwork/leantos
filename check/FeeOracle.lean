import Fees

open Transfer

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some ns := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid decimal")
    let (fee, part) ← match ns with
      | [0, lump, bit, cell, frac, cells, bits] =>
        let p : MsgPrices := ⟨lump, bit, cell, frac⟩
        let x := p.forward ⟨cells, bits⟩
        pure (x, p.first x)
      | [1, limit, flat, price, used] =>
        pure (GasPrices.fee ⟨limit, flat, price⟩ used, 0)
      | [2, bit, cell, cells, bits, t, owed] =>
        pure (RentPrices.due ⟨bit, cell⟩ ⟨cells, bits⟩ t owed, 0)
      | [3, hi, lo] => pure (shiftUp (hi * 2^64 + lo), 0)
      | _ => throw (IO.userError "unexpected row")
    IO.println s!"{fee} {part} {min fee (2^64)}"
