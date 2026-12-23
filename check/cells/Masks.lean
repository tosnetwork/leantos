import Cells
import Std.Data.HashMap
open Cells Levels

def values (m : Nat) (bytes : List Nat) : List Roots.Observation :=
  let n := count m
  (List.range n).map (fun i =>
    (bytes[32*n+2*i]! * 256 + bytes[32*n+2*i+1]!, (bytes.drop (32*i)).take 32))

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (tag::k::n::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "child fields")
    unless tag ≤ 1 && k ≥ 1 && k ≤ 4 && (tag == 0 || k == 2) && n ≤ 24 do
      throw (IO.userError "shape")
    let mut anchors := []
    let mut rest := xs
    for _ in [:k] do
      let m::body := rest | throw (IO.userError "mask")
      unless 0 < m && m < 8 && body.length ≥ 34*count m do throw (IO.userError "anchor width")
      let fields := body.take (34*count m)
      let obs := values m fields
      unless Special.fields obs == fields do throw (IO.userError "anchor bytes")
      anchors := (m,obs)::anchors
      rest := body.drop fields.length
    let mut pairs := []
    for _ in [:n] do
      let width::tail := rest | throw (IO.userError "input width")
      unless tail.length ≥ width+32 do throw (IO.userError "pair")
      pairs := (tail.take width,(tail.drop width).take 32)::pairs
      rest := tail.drop (width+32)
    let table := Std.HashMap.ofList pairs
    let hash := fun key => table.getD key []
    unless rest.isEmpty && pairs.all (fun p => hash p.1 == p.2) do throw (IO.userError "digest")
    let children := anchors.reverse.map fun p => (p.1,anchor hash p.1 p.2)
    let u := tag == 1
    let d2 := if u then 138 else 2
    let p := Union.output u children
    let initial := Union.observe hash u children [171] d2
    let other := sweep (Union.step hash u children [171] d2) (upper p) none
    unless initial == other && children.all (fun c => c.2.all Admit.good) do
      throw (IO.userError "union sweep")
    let layers := Union.wrappers p
    let ok := accepted hash 1024 layers p initial
    let mut out := [ok.toNat,p]
    let mut mask := p
    let mut obs := initial
    for _ in [:layers] do
      unless obs.all Admit.good do throw (IO.userError "partial")
      out := out ++ Special.table obs
      obs := wrap hash mask obs
      mask := mask/2
    unless mask == 0 && obs.length == 1 && obs.all Admit.good do throw (IO.userError "root")
    IO.println (String.intercalate " " ((out ++ Special.table obs).map toString))
