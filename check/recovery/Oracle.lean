import Recovery
open Recovery

def main (args : List String) : IO Unit := do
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
