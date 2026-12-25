import Machine

open Machine.Digests

def main : IO Unit := do
  for p in allProfiles do
    let args := inputShape p
    let gs := (candidates p).eraseDups
    unless classification p && gs.contains (cap p) do throw (IO.userError "selector")
    for g in gs do
      unless domain p g && g ≤ cap p do throw (IO.userError "budget")
      let modes := if missing p then [0] else if g = cap p then [1,2] else [1]
      for mode in modes do
        let xs := match mode with
          | 0 => []
          | 1 => [.null,.int,.int]
          | _ => List.replicate (255-args.length) Slot.int
        let some (code,used,out) := onStack p g (xs ++ args)
          | throw (IO.userError "operand segment")
        let (status,spent,values) := observe p g
        unless status == code && spent == used && out.length ≤ 257 do
          throw (IO.userError "stack shape")
        let fields := [mode,g,code,used,(key p).length,values.length,args.length] ++
          key p ++ values ++ args.map slotId ++ out.map slotId
        IO.println (String.intercalate " " (fields.map toString))
