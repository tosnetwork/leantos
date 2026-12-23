import Machine

private def number (bytes : List Nat) : Int :=
  let value : Nat := bytes.foldr (fun b n => b + 256*n) 0
  (value : Int) - if bytes[32]! = 255 then 256^33 else 0

private def octets (v : Int) : List Nat :=
  let n := (v % (256^33)).toNat
  (List.range 33).map fun i => (n >>> (8*i)) % 256

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key::2034::k::f::t::s::g::bs) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "division input")
    if k > 12 || f > 15 || t > 3 || s > 258 || g > 200 ||
        ([2,5,7].contains k && (s < 2 || s > 257)) ||
        ([0,3,8,10].contains k && s != 1) ||
        bs.length != 132 || bs.any (· > 255) ||
        [32,65,98,131].any (fun i => bs[i]! != 0 && bs[i]! != 255) then
      throw (IO.userError "division bounds")
    let word := fun i => number ((bs.drop i).take 33)
    let (status,gas,out) := Machine.Division.run k f t s g (word 0) (word 33) (word 66) (word 99)
    let data := if status == 0 then out.flatMap octets else out.map Int.toNat
    IO.println (String.intercalate " " ((key::status::gas::data).map toString))
