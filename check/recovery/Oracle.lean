import Recovery
open Recovery

def main (args : List String) : IO Unit := do
  if args.head! == "archive" then
    let mut rest := args.tail!
    while !rest.isEmpty do
      match rest with
      | size :: master :: shard :: target :: pos :: flags :: tail =>
        let n := size.toNat!
        let s : Archive.State := ⟨master.toNat!, shard.toNat!⟩
        let side := target.toNat!
        let f := flags.toNat!
        if s.master > n || s.shard > s.master || side > 1 || f > 3 then
          throw <| IO.userError "archive bounds"
        let a : Archive.Attempt := ⟨side == 1,⟨pos.toNat!,f.testBit 0,f.testBit 1⟩⟩
        let t := Archive.step n s a
        IO.println s!"{t.master} {t.shard} {Archive.receipt n s a}"
        rest := tail
      | _ => throw <| IO.userError "archive event"
    return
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
        let limit := ready.toNat!
        let durable := b.toNat!
        if durable > 1 || sent > limit then throw <| IO.userError "queue bounds"
        sent := acknowledge sent p.toNat! limit m.toNat! front.toNat! (durable == 1)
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
