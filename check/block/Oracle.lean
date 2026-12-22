import Block
open Block

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (old :: post :: code :: count :: fields) :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError "header")
    let mut s := empty code
    let mut fields := fields
    for i in [:count] do
      let a::b::c::p::h::lt::fee::abort::exit::bounce::input::n::rest := fields
        | throw (IO.userError "event")
      if rest.length < n then throw (IO.userError "outputs")
      let out := rest.take n
      fields := rest.drop n
      s := step s ⟨a,b,c,p,h,lt,fee,abort,exit,bounce,input,out⟩
      IO.println s!"{i} {s.code} {h} {c} {s.fees} {abort} {exit} {bounce} {input} {n} {s.sent.length}"
      for (hash,j) in out.zipIdx do IO.println s!"{i} {j} {hash}"
    unless fields.isEmpty do throw (IO.userError "extra fields")
    let (root,paid,received,sent) := publish old post s
    IO.println s!"{s.code} {root} {paid} {received} {sent.length}"
