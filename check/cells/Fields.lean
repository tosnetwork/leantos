import Cells
open Cells

def observation (xs : List Nat) : Roots.Observation :=
  (xs[32]! * 256 + xs[33]!,xs.take 32)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (bits :: n :: tail) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "field input")
    let refs := tail.take n
    let data := tail.drop n
    let payload := data.drop 68
    unless 8 ≤ bits && bits < 1024 && n ≤ 4 && refs.all (· < 2) &&
        data.length = 68 + (bits+7)/8 && data.all (· < 256) do
      throw (IO.userError "field domain")
    let pool := [observation data, observation (data.drop 34)]
    let c : Record := ⟨true,bits%8 != 0,payload,refs⟩
    IO.println (Special.judge pool c).toNat
