import Cells
open Cells.Payload

def main : IO Unit := do
  let mut out := ByteArray.empty
  for d in [:256] do
    let n := count d
    for fill in [0,255] do
      if n ≤ 1 && fill != 0 then continue
      for x in [:(if n = 0 then 1 else 256)] do
        let xs := if n = 0 then [] else List.replicate (n-1) fill ++ [x]
        let bits := decode d x
        unless cpp d x == bits && rust d xs == bits do
          throw (IO.userError "payload projections disagree")
        if let some b := bits then
          unless descriptor b == d do throw (IO.userError "payload descriptor")
        let b := bits.getD 65535
        out := ((out.push n.toUInt8).push b.toUInt8).push (b/256).toUInt8
  (← IO.getStdout).write out
