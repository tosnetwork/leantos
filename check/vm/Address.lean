import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key::2032::k::t::h::n::r::b::g::words) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "address input")
    if k > 15 || t > 3 || h > 2047 || n > 1023 || r > 4 || b > 1025 || g > 200 ||
        (k < 12 && b != 1025) || words.length != 8 || words.any (· ≥ 2^32) then
      throw (IO.userError "address bounds")
    let (code,gas,stack) := Machine.Address.run k t h n r b g words
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
