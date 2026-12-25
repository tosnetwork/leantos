import Machine
open Machine Machine.Credit

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (index::a::b::c::m::code) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "credit syntax")
    unless c > 0 && c ≤ m && m ≤ 10000 && a ≤ 10003 && b ≤ 10003 &&
        code.length ≤ 16 && code.all (· ≤ 255) do
      throw (IO.userError "credit domain")
    let some (fs,z) := (Flow.parse 2 code).orElse fun _ =>
      (Flow.parse 1 code).orElse fun _ => Flow.parse 0 code
      | throw (IO.userError "credit body")
    unless code == Flow.wire fs z do throw (IO.userError "credit roundtrip")
    let r := creditRun c m [a,b] fs z
    unless r == fromProbe (probe a b c m) (Flow.build fs z) do
      throw (IO.userError "credit prefix")
    IO.println (String.intercalate " " ((index::r.code::r.spent::r.credit::r.budget::r.saved::r.stack).map toString))
