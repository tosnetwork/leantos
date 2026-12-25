import PlanData
import Bridge
open Pair

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:14] do
    let a := plans[i]!
    if !(a.all (fun v => decide (-208 ≤ v ∧ v ≤ 20000 ∧ v ≠ 0))) then throw (IO.userError "plan token")
    if !(a.filter (· < 0)).Nodup then throw (IO.userError "duplicate read")
    if (charges [] a).sum != Machine.VMExtensions.price (i/2) (i%2) then
      throw (IO.userError "tariff")
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad number")
    match xs with
    | [key,2044,k,t,g] =>
      if k ≥ 7 || t ≥ 3 || g > 100000 || !Machine.VMExtensions.admissible k t g then
        throw (IO.userError "outside original domain")
      let (code,used,data) := Machine.VMExtensions.run k t g
      if t < 2 && cold k t g plans[2*k+t]! != (code,used,data) then
        throw (IO.userError "cold projection")
      IO.println (String.intercalate " " ((key::code::used::data).map toString))
    | [key,2045,i,j,g] | [key,i,j,g] =>
      if i ≥ 14 || j ≥ 14 || g > 100000 then throw (IO.userError "pair bounds")
      let synthetic := xs.length == 5
      if synthetic && (i != 12 || j != 13) then throw (IO.userError "repeat domain")
      let a := plans[i]!
      let b := if synthetic then [500,3000,-206,-206] else plans[j]!
      let argsA := List.replicate arities[i]! (i+16)
      let argsB := List.replicate arities[j]! (j+16)
      let outputA := List.replicate widths[i]! i
      let outputB := List.replicate widths[j]! j
      let ((code,used,steps),arg,count,post) := Bridge.run g (a.map Bridge.token) (b.map Bridge.token)
        argsA argsB outputA outputB (argsA ++ (argsB ++ [41,42]))
      let some tags := post | throw (IO.userError "stack transition")
      if !synthetic && ((code,used,steps) != result a b g || count != hits a b) then
        throw (IO.userError "clean plan projection")
      IO.println (String.intercalate " " (([key,code,used,steps,arg,count] ++ tags).map toString))
    | _ => throw (IO.userError "bad schema")
