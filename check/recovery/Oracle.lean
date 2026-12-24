import Recovery
open Recovery

def main (args : List String) : IO Unit := do
  if args.head! == "delivery" then
    let mut rest := args.tail!
    while !rest.isEmpty do
      match rest with
      | initial :: events :: tail =>
        let mut a := initial.toNat!
        let flags := events.toNat!
        if 2 < a || 512 ≤ flags then throw <| IO.userError "delivery flags"
        for i in [0:3] do
          let same := flags.testBit (3*i)
          let mid := sourceStage a same (flags.testBit (3*i+1))
          a := sourceRelease mid same (flags.testBit (3*i+2))
          IO.println s!"{mid} {a}"
        rest := tail
      | _ => throw <| IO.userError "delivery event"
    return
  if args.head! == "startup" then
    let mut rest := args.tail!
    while !rest.isEmpty do
      match rest with
      | mask :: writes :: tail =>
        let v := mask.toNat!
        let b := writes.toNat!
        if 16 ≤ v || 8 ≤ b then throw <| IO.userError "startup flags"
        let a := durablePrefix (v.testBit 0) (v.testBit 1) (v.testBit 2) (v.testBit 3)
        let next := repair a (b.testBit 0)
        let mid := repair next (b.testBit 1)
        IO.println s!"{a} {next} {mid} {repair mid (b.testBit 2)}"
        rest := tail
      | _ => throw <| IO.userError "startup event"
    return
  if args.head! == "queue" then
    let mut sent := 0
    let mut rest := args.tail!
    while !rest.isEmpty do
      match rest with
      | p :: ready :: m :: front :: b :: tail =>
        sent := acknowledge sent p.toNat! ready.toNat! m.toNat! front.toNat! (b == "1")
        IO.println sent
        rest := tail
      | _ => throw <| IO.userError "queue event"
    return
  let size := args.head!.toNat!
  let mut d := 0
  let mut pairs := args.tail!
  while !pairs.isEmpty do
    let p := pairs.head!.toNat!
    let flags := pairs.tail!.head!.toNat!
    let slot := emit size d ⟨p, flags % 2 == 1, flags ≥ 2⟩
    d := advance size d ⟨p, flags % 2 == 1, flags ≥ 2⟩
    IO.println s!"{d} {slot}"
    pairs := pairs.tail!.tail!
