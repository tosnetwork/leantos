import Cells
open Cells

def structural (cs : List Record) : Bool :=
  !cs.isEmpty && cs.zipIdx.all (fun (c,i) =>
    c.refs.all (forward i cs.length) &&
    (!c.odd || (c.payload.getLast?.getD 0) % 128 != 0))

-- Backward traversal. Each validated child is already in the suffix.
def bounded (cs : List Record) : Bool := Id.run do
  let mut depths := #[]
  for c in cs.reverse do
    let mut depth := 0
    for j in c.refs do
      depth := max depth (depths[cs.length-1-j]! + 1)
    if depth > 1024 then return false
    depths := depths.push depth
  return true

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some bytes := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "input")
    if bytes.length > 65535 || bytes.any (· > 255) then throw (IO.userError "profile")
    let flags := bytes[4]?.getD 0
    let idx := decide (flags ≥ 128)
    let crc := decide (flags % 128 ≥ 64)
    let cache := decide (flags % 64 ≥ 32)
    let w := flags%32
    let z := bytes[5]?.getD 0
    let parsed := if 0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 then
        if cache then (if idx then Cache.parse crc w z bytes else none)
        else Frame.parse idx crc w z bytes
      else none
    let out := match parsed with
      | some (roots,cs) =>
        if !roots.isEmpty && roots.all (· < cs.length) &&
            structural cs && bounded cs then
          if cache then Cache.frame crc w z roots cs else Frame.frame idx crc w z roots cs
        else [256]
      | none => [256]
    if let some cs := unpack bytes then
      let original := if structural cs then pack cs else [256]
      if out != original then throw (IO.userError "compact disagreement")
    IO.println (String.intercalate " " (out.map toString))
