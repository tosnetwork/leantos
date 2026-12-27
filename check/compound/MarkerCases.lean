import DynamicMarker

open DynamicRoute

-- Extra noncanonical command rows, separate from the instruction catalog.
def main : IO Unit := do
  let mut counts := Array.replicate 12 0
  for o in [96,97,98,99,100,101,103,105,106,107] do
    let pair := o == 99 || o == 100
    for n in [0,1,2,3,16,254] do
      for m in [1,2,4294967295] do
        let group := if pair then (if m == 1 then 0 else 1) else (if m == 1 then 2 else 3)
        let offset := [2,1,1,0][group]!
        if n < offset then continue
        for x in [0,1,3,2147483646,2147483647,4294967295] do
          let a := args o n x 0 m
          let f := err o a
          if a.missing != 0 || a.xs.length + offset != n || extra o a != 0 then
            throw (IO.userError "unexpected marker read")
          for g in [17,18,22,23,67,68] do
            let r := restored o n x 0 m g
            let z := DynamicCommand.receipt o n x 0 m g
            let same := z == r
            let predicted := g < 18 || (f != 0 && (g < 68 || f == 2))
            if same != predicted || same != (Compound.wire 1 z == Compound.wire 1 r) then
              throw (IO.userError "unexpected packet comparison")
            let column := if same then 0 else if z.1 == r.1 then 1 else 2
            if column == 1 && (z != (14,68,[68]) || r != (14,23,[23])) then
              throw (IO.userError "unexpected gas disagreement")
            let i := 3 * group + column
            counts := counts.set! i (counts[i]! + 1)
  IO.println (String.intercalate " " (counts.toList.map toString))
