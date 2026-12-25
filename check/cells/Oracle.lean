import Cells
open Cells

open Cells.Graph (structural)

def validGraph (table : List Nat) (cs : List Record) : IO Bool := do
  let some ok := Graph.validGraph table cs 1024
    | throw (IO.userError "depth disagreement")
  return ok

def restore (core : List Nat) (flags : Nat) (reserved crc : Bool) (bytes : List Nat)
    (good : Bool) : List Nat :=
  let raw := core.set 4 flags
  let regenerated := if reserved && crc then raw ++ Frame.checksum raw else raw
  if good && regenerated == bytes then regenerated else [256]

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some fields := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "input")
    if fields.head? == some 258 || fields.head? == some 259 || fields.head? == some 260 then
      let raw := fields.drop 1
      if raw.length > 65535 || raw.any (· > 255) then throw (IO.userError "profile")
      if !Minimum.header raw then
        IO.println "256"
        continue
      let op := if fields.head? == some 258 then Order.canonical
        else if fields.head? == some 259 then Sharing.canonical else Chains.canonical
      let accepted := op raw
      if let some canonical := accepted then
        unless op canonical == some canonical do
          throw (IO.userError "unstable canonical encoding")
        -- Identity exposes nested representations for these bounded profiles.
        -- Native digest checks use the separate Python oracle.
        if fields.head? == some 258 then
          let some before := Order.observations id raw | throw (IO.userError "input roots")
          unless Order.observations id canonical == some before do
            throw (IO.userError "reordered roots")
        else if fields.head? == some 259 then
          let some before := Sharing.observation id raw | throw (IO.userError "input graph")
          unless Sharing.observation id canonical == some before do
            throw (IO.userError "merged root")
        else
          let some before := Chains.digest id raw | throw (IO.userError "input chains")
          unless Chains.digest id canonical == some before do
            throw (IO.userError "chain root")
      let out := accepted.getD [256]
      IO.println (String.intercalate " " (out.map toString))
      continue
    let bytes := fields.takeWhile (· != 257)
    let table := fields.drop (bytes.length+1)
    if table.any (· > 255) then throw (IO.userError "observation")
    if bytes.length > 65535 || bytes.any (· > 255) then throw (IO.userError "profile")
    if !Minimum.header bytes then
      IO.println "256"
      continue
    if let some plain := Stored.stripRoot (table.take 34) bytes then
      -- A second marked record needs the general reader below.
      if let some cs := unpack plain then
        let result := if (← validGraph table cs) then
            Stored.insertRoot (table.take 34) (pack cs) else [256]
        IO.println (String.intercalate " " (result.map toString))
        continue
    let magic := bytes.take 4
    let oldCrc := magic == Legacy.tag true
    let legacy := oldCrc || magic == Legacy.tag false
    let flags := bytes[4]?.getD 0
    let idx := decide (flags ≥ 128)
    let crc := if legacy then oldCrc else decide (flags % 128 ≥ 64)
    let cache := decide (flags % 64 ≥ 32)
    let w := flags%8
    let z := bytes[5]?.getD 0
    -- The generic reader ignores bits 3 and 4. Check the checksum over
    -- the received bytes, retaining those bits on re-encoding.
    let reserved := !legacy && flags%32 ≥ 8
    let encoded := if reserved then
        let core := if crc then bytes.take (bytes.length-4) else bytes
        core.set 4 (Frame.flag idx false w + cache.toNat*32)
      else bytes
    let parsed := if 0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 then
        if legacy then Legacy.decode crc bytes
        else if cache then (if idx then Cache.parse (crc && !reserved) w z encoded else none)
        else Frame.parse idx (crc && !reserved) w z encoded
      else none
    if parsed.isNone && legacy && !table.isEmpty && 0 < w && w ≤ 4 && 0 < z && z ≤ 8 then
      if let some (roots,items) := MarkedLegacy.checked crc (flags/8) w z table bytes then
        let cs := items.map Prod.fst
        let good := roots == [0] && (← validGraph table cs)
        let result := if good then MarkedLegacy.frame crc (flags/8) w z items else [256]
        IO.println (String.intercalate " " (result.map toString))
        continue
    -- Generic level-zero records carrying explicit metadata. Check offsets
    -- and CRC over the marked representation, then inspect the plain graph.
    if parsed.isNone && !legacy && (!cache || idx) && !table.isEmpty &&
        0 < w && w ≤ 4 && 0 < z && z ≤ 8 then
      let marked := if cache then MarkedCache.checked (crc && !reserved) w z table encoded
        else Marked.checked idx (crc && !reserved) w z table encoded
      if let some (roots,items) := marked then
        let cs := items.map Prod.fst
        let good := Graph.rooted roots cs &&
          (← validGraph table cs)
        let core := if cache then MarkedCache.frame (crc && !reserved) w z roots items
          else Marked.frame idx (crc && !reserved) w z roots items
        let result := restore core flags reserved crc bytes good
        IO.println (String.intercalate " " (result.map toString))
        continue
    let out ← match parsed with
      | some (roots,cs) => do
        if Graph.rooted roots cs &&
            (← validGraph table cs) then
          pure <| if legacy then Legacy.frame crc (flags/8) w z cs
          else
            let core := if cache then Cache.frame (crc && !reserved) w z roots cs
              else Frame.frame idx (crc && !reserved) w z roots cs
            restore core flags reserved crc bytes true
        else pure [256]
      | none => pure [256]
    if let some cs := unpack bytes then
      let original := if structural table cs then pack cs else [256]
      if out != original then throw (IO.userError "compact disagreement")
    IO.println (String.intercalate " " (out.map toString))
