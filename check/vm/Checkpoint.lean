import Machine

def original : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2045,m,j,k,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "checkpoint input")
    if m ≥ 4 || j ≥ 2 || k ≥ 4 || t ≥ 2 || g > 400 then
      throw (IO.userError "checkpoint bounds")
    let (code,used,values) := Machine.Checkpoint.run m j k t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))

open Machine.Checkpoint

def repeated : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (index::rev::i::j::k::g::bs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "repeated commit input")
    if rev > 1 || i > 14 || j > 14 || k > 14 || g > 1345 then
      throw (IO.userError "repeated commit bounds")
    let some plan := Packet.parse bs | throw (IO.userError "repeated commit packet")
    unless plan = ⟨rev == 1,i,j,k⟩ do throw (IO.userError "repeated commit plan")
    let some (c,fee,values) := Packet.run bs g | throw (IO.userError "repeated commit events")
    let some es := Packet.decode bs | throw (IO.userError "repeated commit decode")
    let h := Machine.Checkpoint.cost (LastPaid.paid g 0 es)
    let steps := Meter.counter g 0 es
    unless h ∈ Meter.starts 0 es && Meter.observe h 0 Multi.initial es == (steps,c,fee,values) do
      throw (IO.userError "repeated commit representative")
    let (a,b) := Closed.expected g i j k (rev == 1)
    unless values.take 2 == [a,b] do throw (IO.userError "saved pair")
    IO.println (String.intercalate " " ((index::c::fee::steps::h::values).map toString))

def main (args : List String) : IO Unit := do
  match args with
  | [] => original
  | ["--repeated"] => repeated
  | _ => throw (IO.userError "checkpoint arguments")
