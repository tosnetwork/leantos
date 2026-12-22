import Elector
open Elector

def elect (a b ta tb factor maximum floor prize clock active : Nat) : List Nat := Id.run do
  let first := before a b ta tb
  let hi := min 100 (max a b)
  let lo := min 100 (min a b)
  let x := if hi ≥ 5 then hi else 0
  let y := if maximum = 2 ∧ lo ≥ 5 then lo + min hi (min factor 131072 * lo / 65536) else 0
  let n := choose x y floor
  if n = 0 then return [0,0,0,0,0,0,0,0]
  let total := max x y
  let low := if n = 2 then lo else 0
  let sa := if first then total-low else low
  let sb := total-sa
  let u := lock ⟨a,0,0,[]⟩ a sa
  let v := lock ⟨b,0,0,[]⟩ b sb
  let due := decide (20 ≤ clock ∧ active ≠ 1)
  let pay := fun s z => if due then exit s 1 z (bonus prize z total) else s
  let ca := (pay (pay u sa) sa).credit
  let cb := (pay (pay v sb) sb).credit
  return [n,if first then 1 else 2,total,u.credit,v.credit,ca,cb,
    if due then a+b+prize-ca-cb else 0]

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [a,b,ta,tb,f,m,h,p,t,c] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "row")
    IO.println (String.intercalate " " ((elect a b ta tb f m h p t c).map toString))
