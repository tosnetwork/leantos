import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2013 :: k :: budget :: tag :: n :: r :: t :: bs) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "integer store input")
    if !(k < 16 || (40 ≤ k && k ≤ 43) || k == 202 || k == 203) ||
        n > 1023 || r > 4 || tag > 6 || t > 262 || bs.length != 33 ||
        bs.any (· > 255) || !(bs.getLast? == some 0 || bs.getLast? == some 255) then
      throw (IO.userError "integer store bounds")
    let raw := bs.foldr (fun b z => b + 256*z) 0
    let x := Int.ofNat raw - (if raw ≥ 2^263 then 256^33 else 0)
    let (code,gas,stack) := IntegerStore.run k budget tag n t x
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
