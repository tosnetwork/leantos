import Recovery
open Recovery

def main (args : List String) : IO Unit := do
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
