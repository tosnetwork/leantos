import Recovery
open Recovery

-- Match the unsigned decimal arguments accepted by the checked Rattle driver.
-- An invalid numeral must fail the invocation, never supply a default zero.
private def field (s : String) : IO Nat := do
  let digits := if s.startsWith "+" then (s.drop 1).toString else s
  let some n := digits.toNat? | throw <| IO.userError "unsigned decimal"
  if n > 4294967295 then throw <| IO.userError "unsigned overflow"
  return n

def main (args : List String) : IO Unit := do
  let mode :: input := args | throw <| IO.userError "missing recovery mode"
  if mode == "close" then
    let mut rest := input
    while !rest.isEmpty do
      match rest with
      | initial :: fence :: first :: second :: tail =>
        let n ← field initial
        let f ← field fence
        if n > 3 || f > 1 then throw <| IO.userError "close state"
        let mut s : Close.State := ⟨Close.layout n,f == 1⟩
        for raw in [first,second] do
          let tag ← field raw
          let a ← if tag = 18 then pure Close.Action.reopen else do
            let pos := tag / 6
            if h : pos < 3 then
              let result : Close.Result := match tag / 2 % 3 with
                | 0 => .ok
                | 1 => .missed
                | _ => .stored
              pure (Close.Action.write ⟨⟨pos,h⟩,tag % 2 == 1,result⟩)
            else throw <| IO.userError "close stage"
          let slot := emit 3 (Close.phase s.disk) (Close.event s a)
          s := Close.step s a
          let mask := match Close.visible s with
            | none => 16
            | some d => d.payload.toNat + d.offer.toNat*2 + d.released.toNat*4 + d.journal.toNat*8
          IO.println s!"{Close.phase s.disk} {mask} {slot}"
        rest := tail
      | _ => throw <| IO.userError "close pair"
    return
  if mode == "joint" then
    let count :: fields := input | throw <| IO.userError "missing block count"
    let count ← field count
    let mut rest := fields
    let mut blocks : Array (List Nat) := #[]
    let mut fees : Array Nat := #[]
    for _ in [0:count] do
      match rest with
      | fee :: n :: tail =>
        let size ← field n
        if tail.length < size then throw <| IO.userError "missing outputs"
        blocks := blocks.push (← (tail.take size).mapM field)
        fees := fees.push (← field fee)
        rest := tail.drop size
      | _ => throw <| IO.userError "missing block"
    let chain := blocks.toList
    let charges := fees.toList
    let mut s := Joint.empty
    while !rest.isEmpty do
      match rest with
      | kind :: pos :: msg :: durable :: tail =>
        let p ← field pos
        let m ← field msg
        let b ← field durable
        if b > 1 then throw <| IO.userError "joint durability"
        let a ← match kind with
          | "block" =>
            if m != 0 then throw <| IO.userError "block payload"
            pure (Joint.Action.block ⟨p,true,b == 1⟩)
          | "ack" => pure (Joint.Action.ack p m (b == 1))
          | _ => throw <| IO.userError "joint operation"
        s := Joint.step chain id s a
        let paid := (charges.take s.done).sum
        let next := s.box.pending.head?.getD 0
        let last := s.box.claimed.getLast?.getD 0
        IO.println s!"{s.done} {s.box.published.length} {s.box.claimed.length} {paid} {next} {last}"
        rest := tail
      | _ => throw <| IO.userError "joint row"
    return
  if mode == "archive" then
    let mut rest := input
    while !rest.isEmpty do
      match rest with
      | size :: master :: shard :: target :: pos :: flags :: tail =>
        let n ← field size
        let s : Archive.State := ⟨(← field master), (← field shard)⟩
        let side ← field target
        let f ← field flags
        if s.master > n || s.shard > s.master || side > 1 || f > 3 then
          throw <| IO.userError "archive bounds"
        let a : Archive.Attempt := ⟨side == 1,⟨(← field pos),f.testBit 0,f.testBit 1⟩⟩
        let t := Archive.step n s a
        IO.println s!"{t.master} {t.shard} {Archive.receipt n s a}"
        rest := tail
      | _ => throw <| IO.userError "archive event"
    return
  if mode == "delivery" then
    let mut rest := input
    while !rest.isEmpty do
      match rest with
      | initial :: events :: tail =>
        let mut a ← field initial
        let flags ← field events
        if 2 < a || 512 ≤ flags then throw <| IO.userError "delivery flags"
        for i in [0:3] do
          let same := flags.testBit (3*i)
          let mid := sourceStage a same (flags.testBit (3*i+1))
          a := sourceRelease mid same (flags.testBit (3*i+2))
          IO.println s!"{mid} {a}"
        rest := tail
      | _ => throw <| IO.userError "delivery event"
    return
  if mode == "startup" then
    let mut rest := input
    while !rest.isEmpty do
      match rest with
      | mask :: writes :: tail =>
        let v ← field mask
        let b ← field writes
        if 16 ≤ v || 8 ≤ b then throw <| IO.userError "startup flags"
        let a := durablePrefix (v.testBit 0) (v.testBit 1) (v.testBit 2) (v.testBit 3)
        let next := repair a (b.testBit 0)
        let mid := repair next (b.testBit 1)
        IO.println s!"{a} {next} {mid} {repair mid (b.testBit 2)}"
        rest := tail
      | _ => throw <| IO.userError "startup event"
    return
  if mode == "queue" then
    let mut sent := 0
    let mut rest := input
    while !rest.isEmpty do
      match rest with
      | p :: ready :: m :: front :: b :: tail =>
        let limit ← field ready
        let durable ← field b
        if durable > 1 || sent > limit then throw <| IO.userError "queue bounds"
        sent := acknowledge sent (← field p) limit (← field m) (← field front) (durable == 1)
        IO.println sent
        rest := tail
      | _ => throw <| IO.userError "queue event"
    return
  let size ← field mode
  let mut d := 0
  let mut pairs := input
  while !pairs.isEmpty do
    let pos :: mask :: tail := pairs | throw <| IO.userError "cursor event"
    let p ← field pos
    let flags ← field mask
    if flags > 3 then throw <| IO.userError "cursor flags"
    let slot := emit size d ⟨p, flags % 2 == 1, flags ≥ 2⟩
    d := advance size d ⟨p, flags % 2 == 1, flags ≥ 2⟩
    IO.println s!"{d} {slot}"
    pairs := tail
