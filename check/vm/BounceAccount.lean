import BounceDescription

namespace Machine.BounceAccount
open Machine.AddressStore Machine.BounceDecision Machine.BounceDescription

inductive Account where
  | absent
  | active (address : Bits) (paidThrough endTime balance cells bits : Nat)
  deriving DecidableEq

def Account.balance : Account → Nat
  | .absent => 0
  | .active _ _ _ amount _ _ => amount

def Account.status : Account → Bits
  | .absent => [true,true]
  | .active .. => [true,false]

def Account.atAddress (address : Bits) : Account → Bool
  | .absent => true
  | .active addr .. => addr == address

def extra : Bits → Option (Option Nat × Bits)
  | false::false::false::tail => some (none,tail)
  | false::false::true::tail => (takeWord 256 tail).map (fun x => (some x.1,x.2))
  | _ => none

def optional (n : Nat) : Bits → Option Bits
  | [] => none
  | false::tail => some tail
  | true::tail => (takeWord n tail).map Prod.snd

def activeLayout (xs : Bits) (refs : List Nat) : Option Unit := do
  let tail ← optional 5 xs
  let [code,data,library] ← optional 2 tail | none
  guard (refs.length = code.toNat + data.toNat + library.toNat)

def rawLayout (p : Payload) : Option ((Account × Nat) × Option Nat) := do
  match p with
  | ([false],[]) => return ((.absent,0),none)
  | (true::xs,refs) =>
    let (addr,a) ← getEndpoint xs
    let (cells,b) ← variableWord 3 7 a
    let (bits,c) ← variableWord 3 7 b
    let (stored,d) ← extra c
    let (paid,false::e) ← takeWord 32 d | none
    let (lt,f) ← takeWord 64 e
    let (amount,false::true::state) ← variableWord 4 16 f | none
    activeLayout state refs
    return ((.active addr paid lt amount cells bits,e.length),stored)
  | _ => none

def details (p : Payload) : Option ((Account × Nat) × Bool) :=
  (rawLayout p).map (fun x => (x.1,x.2.isSome))

def layout (p : Payload) : Option (Account × Nat) := (details p).map Prod.fst

def decode (p : Payload) : Option Account := (layout p).map Prod.fst

def fromShard (read : Read) (wrapper : Payload) : Option Account := do
  let s ← shard wrapper
  let cell ← read s.accountKey
  decode cell

def Account.current (clock : Clock) (special : Bool) : Account → Bool
  | .absent => true
  | .active _ paid lt .. => paid == (if special then 0 else clock.now) && lt == clock.start + 2

def verifyAccounts (read : Read) (steps : Nat) (t : Tariff) (limit requested : Bool)
    (id : Nat) (pre post : Payload) (special : Bool) : Option Bool := do
  let valid ← checkedStep read steps t limit requested id pre post
  let tx ← read id
  let h ← header tx
  let (first,_) ← messages read h.messages
  let input ← getInternal first
  let a ← fromShard read pre
  let b ← fromShard read post
  let funds ← withBalance read steps t limit requested tx a.balance b.balance
  return valid && funds && b.current h.clock special && a.atAddress input.dst && b.atAddress input.dst &&
    (tx.1.drop 691).take 4 == a.status ++ b.status

variable (read : Read) (steps : Nat) (t : Tariff) (limit requested : Bool)
  (id : Nat) (pre post : Payload) (special : Bool)

theorem accepted (ok : verifyAccounts read steps t limit requested id pre post special = some true) :
    checkedStep read steps t limit requested id pre post = some true ∧
    ∃ tx h first last input a b,
      read id = some tx ∧ header tx = some h ∧ messages read h.messages = some (first,last) ∧
      getInternal first = some input ∧ fromShard read pre = some a ∧ fromShard read post = some b ∧
      withBalance read steps t limit requested tx a.balance b.balance = some true ∧
      b.current h.clock special = true ∧ a.atAddress input.dst = true ∧ b.atAddress input.dst = true ∧
      (tx.1.drop 691).take 4 = a.status ++ b.status := by
  unfold verifyAccounts at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true,
    beq_iff_eq,and_assoc] at ok
  obtain ⟨v,hv,tx,ht,h,hh,⟨first,last⟩,hm,input,hi,a,ha,b,hb,f,hf,e,g,rest⟩ := ok
  exact ⟨e ▸ hv,tx,h,first,last,input,a,b,ht,hh,hm,hi,ha,hb,g ▸ hf,rest⟩

theorem conserved (ok : verifyAccounts read steps t limit requested id pre post special = some true) :
    ∃ tx h first last input output a b,
      read id = some tx ∧ header tx = some h ∧ messages read h.messages = some (first,last) ∧
      getInternal first = some input ∧ getInternal last = some output ∧
      fromShard read pre = some a ∧ fromShard read post = some b ∧
      a.balance + input.value.value =
        b.balance + output.value.value + output.fee.value + h.total := by
  obtain ⟨_,tx,_,_,_,_,a,b,ht,_,_,_,ha,hb,ok' ,_⟩ :=
    accepted read steps t limit requested id pre post special ok
  obtain ⟨h,first,last,input,output,hh,hm,hi,ho,eq⟩ :=
    balanceConservation t read steps limit requested tx _ _ ok'
  exact ⟨tx,h,first,last,input,output,a,b,ht,hh,hm,hi,ho,ha,hb,eq⟩

theorem missing (s : Shard) (decoded : shard pre = some s) (absent : read s.accountKey = none) :
    fromShard read pre = none := by
  simp [fromShard,decoded,absent]

theorem absentIff (bits : Bits) (refs : List Nat) :
    decode (false::bits,refs) = some .absent ↔ bits = [] ∧ refs = [] := by
  cases bits <;> cases refs <;> simp [decode,layout,details,rawLayout]

#guard decode ([false],[]) == some .absent
#guard decode ([false],[0]) == none
#guard decode ([true],[]) == none

structure Period where
  since : Nat
  bitRate : Nat
  cellRate : Nat
  masterBit : Nat
  masterCell : Nat

def unitRate (mc : Bool) (cells bits : Nat) (p : Period) :=
  if mc then p.masterBit * bits + p.masterCell * cells
  else p.bitRate * bits + p.cellRate * cells

-- Intersect each period with [paid, now). Prices are supplied in
-- chronological order. Round once, after summing every contribution.
def accrued (mc : Bool) (cells bits paid now : Nat) : List Period → Nat
  | [] => 0
  | [p] => (now - max paid p.since) * unitRate mc cells bits p
  | p::q::ps =>
    (min now q.since - max paid p.since) * unitRate mc cells bits p +
    accrued mc cells bits paid now (q::ps)

def charge (special mc : Bool) (cells bits paid now : Nat) (ps : List Period) :=
  if special || paid == 0 then 0
  else (accrued mc cells bits paid now ps + 65535) / 65536

def due (special mc : Bool) (now : Nat) (ps : List Period) : Account → Nat
  | .absent => 0
  | .active _ paid _ _ cells bits => charge special mc cells bits paid now ps

def priced (read : Read) (steps : Nat) (t : Tariff) (limit requested : Bool)
    (id : Nat) (pre post : Payload) (special mc : Bool) (ps : List Period) : Option Bool := do
  let valid ← verifyAccounts read steps t limit requested id pre post special
  let a ← fromShard read pre
  let tx ← read id
  let h ← header tx
  let r ← receipt read limit requested h.description
  return valid && r.storageFee == due special mc h.clock.now ps a

variable (mc : Bool) (cells bits paid now : Nat) (ps : List Period)

theorem splitAccrued (mid : Nat) (lo : paid ≤ mid) (hi : mid ≤ now) :
    accrued mc cells bits paid now ps =
      accrued mc cells bits paid mid ps + accrued mc cells bits mid now ps := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    cases tail with
    | nil =>
      simp only [accrued]
      rw [← Nat.add_mul]
      congr 1
      omega
    | cons q ps =>
      simp only [accrued,ih]
      have span : min now q.since - max paid p.since =
          (min mid q.since - max paid p.since) + (min now q.since - max mid p.since) := by omega
      rw [span,Nat.add_mul]
      omega

theorem ceiling (budget : Nat) (normal : special = false) (init : paid ≠ 0) :
    charge special mc cells bits paid now ps ≤ budget ↔
      accrued mc cells bits paid now ps ≤ budget * 65536 := by
  simp [charge,normal,init]
  omega

theorem noElapsed (h : now ≤ paid) : accrued mc cells bits paid now ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    cases tail with
    | nil =>
      simp only [accrued,show now - max paid p.since = 0 by omega,Nat.zero_mul]
    | cons q ps =>
      simp only [accrued,ih,show min now q.since - max paid p.since = 0 by omega,
        Nat.zero_mul,Nat.add_zero]

theorem pricedFields (ok : priced read steps t limit requested id pre post special mc ps = some true) :
    verifyAccounts read steps t limit requested id pre post special = some true ∧
    ∃ a tx h r, fromShard read pre = some a ∧ read id = some tx ∧ header tx = some h ∧
      receipt read limit requested h.description = some r ∧
      r.storageFee = due special mc h.clock.now ps a := by
  unfold priced at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨v,hv,a,ha,tx,ht,h,hh,r,hr,yes,eq⟩ := ok
  exact ⟨yes ▸ hv,a,tx,h,r,ha,ht,hh,hr,eq⟩

theorem pricedDebit (ok : priced read steps t limit requested id pre post special mc ps = some true) :
    ∃ a b tx h, fromShard read pre = some a ∧ fromShard read post = some b ∧
      read id = some tx ∧ header tx = some h ∧
      a.balance = b.balance + due special mc h.clock.now ps a := by
  obtain ⟨valid,a,tx,h,r,ha,ht,hh,hr,eq⟩ :=
    pricedFields read steps t limit requested id pre post special mc ps ok
  obtain ⟨_,tx',_,_,_,_,a',b,ht',_,_,_,ha',hb,funds,_⟩ :=
    accepted read steps t limit requested id pre post special valid
  rw [ht] at ht'
  cases ht'
  rw [ha] at ha'
  cases ha'
  obtain ⟨_,j,s,hj,hs,debit⟩ := balanceFields t read steps limit requested tx _ _ funds
  rw [hh] at hj
  cases hj
  rw [hr] at hs
  cases hs
  exact ⟨a,b,tx,h,ha,hb,ht,hh,by rw [debit,eq]⟩

#guard Account.current ⟨7,0,10⟩ true (.active [] 0 9 0 0 0)
#guard !Account.current ⟨7,0,10⟩ true (.active [] 10 9 0 0 0)
#guard Account.current ⟨7,0,10⟩ false (.active [] 10 9 0 0 0)
#guard !Account.current ⟨7,0,10⟩ false (.active [] 0 9 0 0 0)
#guard charge false false 1 0 1 3 [⟨0,0,1,0,0⟩,⟨2,0,1,0,0⟩] == 1
#guard charge false true 1 0 1 3 [⟨0,0,1,0,65536⟩] == 2
#guard charge false true 1 0 0 3 [⟨0,0,1,0,65536⟩] == 0

def recount (read : Read) (steps rootBits : Nat) (refs : List Nat) : Option (Nat × Nat) := do
  let keys ← walk (storageView read) steps refs []
  return (keys.length + 1,rootBits + (keys.map (BounceDecision.width (storageView read))).sum)

def usage (read : Read) (steps : Nat) (wrapper : Payload) : Option Bool := do
  let s ← shard wrapper
  let p ← read s.accountKey
  let (account,n) ← layout p
  match account with
  | .absent => return true
  | .active _ _ _ _ c b => return (← recount read steps n p.2) == (c,b)

theorem recountExact (n : Nat) (refs : List Nat)
    (ok : recount read steps n refs = some (cells,bits)) :
    ∃ keys : List Nat, keys.Nodup ∧ (∀ k, k ∈ keys ↔ Reach (storageView read) refs k) ∧
      cells = keys.length + 1 ∧ bits = n + (keys.map (BounceDecision.width (storageView read))).sum := by
  unfold recount at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨keys,h,rfl,rfl⟩ := ok
  obtain ⟨nd,all⟩ := reachableOnce _ _ _ _ h
  exact ⟨keys,nd,all,rfl,rfl⟩

theorem activeUsage (s : Shard) (p : Payload) (n : Nat) (addr : Bits) (lt amount : Nat)
    (hs : shard post = some s) (hp : read s.accountKey = some p)
    (hl : layout p = some (.active addr paid lt amount cells bits,n)) :
    usage read steps post = some true ↔ recount read steps n p.2 = some (cells,bits) := by
  simp [usage,hs,hp,hl,bind,pure,Option.bind_eq_some_iff]

#guard recount (fun _ => some ([true],[])) 3 4 [1,1] == some (2,5)
#guard recount (fun _ => none) 2 4 [1] == none
def metered := do
  let ok ← priced read steps t limit requested id pre post special mc ps
  let a ← usage read steps pre
  let b ← usage read steps post
  return ok && a && b

theorem meteredIff : metered read steps t limit requested id pre post special mc ps = some true ↔
    priced read steps t limit requested id pre post special mc ps = some true ∧
    usage read steps pre = some true ∧ usage read steps post = some true := by
  simp [metered,bind,pure,Option.bind_eq_some_iff,and_assoc]

/-- Reuse only a previously counted slice with the same ordered reference keys.
    The payload table is shared across both states. -/
def adjust (old new : Nat) (before after : List Nat) (cells bits : Nat) :
    Option (Nat × Nat) := do
  guard (before = after ∧ old ≤ bits)
  return (cells,bits - old + new)

theorem adjustExact (old new : Nat) (before after : List Nat)
    (counted : recount read steps old before = some (cells,bits)) (same : before = after) :
    adjust old new before after cells bits = recount read steps new after := by
  subst after
  unfold recount at counted
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at counted
  obtain ⟨keys,h,rfl,rfl⟩ := counted
  simp [adjust,guard,recount,h,Nat.add_comm]

theorem adjustedUsage (s : Shard) (p : Payload) (old new : Nat) (before : List Nat)
    (addr : Bits) (lt amount nextCells nextBits : Nat)
    (hs : shard post = some s) (hp : read s.accountKey = some p)
    (hl : layout p = some (.active addr paid lt amount nextCells nextBits,new))
    (counted : recount read steps old before = some (cells,bits)) (same : before = p.2) :
    usage read steps post = some true ↔
      adjust old new before p.2 cells bits = some (nextCells,nextBits) := by
  rw [activeUsage read steps post nextCells nextBits paid s p new addr lt amount hs hp hl,
    adjustExact read steps cells bits old new before p.2 counted same]

theorem changedRefs (old new : Nat) (a b : List Nat) (different : a ≠ b) :
    adjust old new a b cells bits = none := by
  simp [adjust,guard,different]

#guard adjust 107 115 [1,2] [1,2] 6 229 == some (6,237)
#guard adjust 115 107 [1,2] [1,2] 6 237 == some (6,229)
#guard adjust 107 107 [1,2] [2,1] 6 229 == none
#guard adjust 107 107 [] [] 1 106 == none
/-- Active v16/17 accounts with validated configuration and normalized slices. -/
def needsFull (store master stored : Bool) (cells : Nat) (a b : List Nat) : Bool :=
  a != b || (store && !master && !stored && decide (25 < cells))

def updateStat (read : Read) (steps : Nat) (store master stored : Bool)
    (cells bits old new : Nat) (a b : List Nat) :=
  if needsFull store master stored cells a b then recount read steps new b
  else adjust old new a b cells bits

variable (store master stored : Bool) (old new : Nat) (a b : List Nat)

theorem fullIff : needsFull store master stored cells a b = true ↔
    a ≠ b ∨ store = true ∧ master = false ∧ stored = false ∧ 25 < cells := by
  simp [needsFull,and_assoc]

theorem updateExact (counted : recount read steps old a = some (cells,bits)) :
    updateStat read steps store master stored cells bits old new a b =
      recount read steps new b := by
  unfold updateStat
  split
  · rfl
  · apply adjustExact read steps cells bits old new a b counted
    apply Classical.byContradiction
    intro h
    exact (by assumption : ¬ needsFull store master stored cells a b = true)
      ((fullIff cells store master stored a b).mpr (.inl h))

theorem detailsLayout (p : Payload) (acc : Account)
    (h : details p = some ((acc,old),stored)) : layout p = some (acc,old) := by
  simp [layout,h]

#guard !needsFull true false false 25 [1] [1]
#guard needsFull true false false 26 [1] [1]
#guard !needsFull true true false 26 [1] [1]
#guard !needsFull true false true 26 [1] [1]
#guard !needsFull false false false 26 [1] [1]
#guard needsFull false true true 1 [1,2] [2,1]

/-- On a rebuild only the presence of a freshly computed hash is checked. -/
def dictionaryOK (store master full : Bool) (threshold count : Nat)
    (prior next : Option Nat) : Bool :=
  if store && !master then
    if full then next.isSome == decide (threshold ≤ count) else next == prior
  else next.isNone

def checkOutput (read : Read) (steps : Nat) (store master : Bool) (threshold : Nat)
    (p q : Payload) : Option Bool := do
  let ((.active _ _ _ _ c w,m),prior) ← rawLayout p | none
  let ((.active _ _ _ _ d v,n),next) ← rawLayout q | none
  let used ← updateStat read steps store master prior.isSome c w m n p.2 q.2
  return used == (d,v) && dictionaryOK store master
    (needsFull store master prior.isSome c p.2 q.2) threshold d prior next

variable (threshold : Nat) (prior next : Option Nat)

theorem reusedDictionary :
    dictionaryOK true false false threshold cells prior next = true ↔ next = prior := by
  simp [dictionaryOK]

theorem rebuiltDictionary :
    dictionaryOK true false true threshold cells prior next = true ↔
      next.isSome = decide (threshold ≤ cells) := by
  simp [dictionaryOK]

theorem outputExact (p q : Payload) (x y : Bits) (i j k l m n d v : Nat)
    (hp : rawLayout p = some ((.active x i j k cells bits,old),prior))
    (hq : rawLayout q = some ((.active y l m n d v,new),next))
    (counted : recount read steps old p.2 = some (cells,bits)) :
    checkOutput read steps store master threshold p q = some true ↔
      recount read steps new q.2 = some (d,v) ∧
      dictionaryOK store master (needsFull store master prior.isSome cells p.2 q.2)
        threshold d prior next = true := by
  simp [checkOutput,hp,hq,updateExact read steps cells bits store master prior.isSome
    old new p.2 q.2 counted,bind,pure,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a,b,h,⟨rfl,rfl⟩,ok⟩
    exact ⟨h,ok⟩
  · rintro ⟨h,ok⟩
    exact ⟨d,v,h,⟨rfl,rfl⟩,ok⟩

#guard dictionaryOK true false true 26 26 none (some 0)
#guard !dictionaryOK true false true 26 25 none (some 0)
#guard !dictionaryOK true false false 26 37 (some 1) (some 2)
#guard dictionaryOK true false false 26 25 (some 0) (some 0)
#guard !dictionaryOK true true false 26 37 (some 0) (some 0)
#guard !dictionaryOK false false true 26 37 none (some 1)

/-- Ordinary cells only. Visit each parent once but retain every incoming edge. -/
def incoming (db : Table) (roots keys : List Nat) :=
  roots ++ keys.flatMap (fun k => ((db k).map StorageCell.refs).getD [])

def ordinaryRows (read : Read) (steps : Nat) (roots : List Nat) :
    Option (List (Nat × Nat × Nat)) := do
  let db := storageView read
  let keys ← walk db steps roots []
  let edges := incoming db roots keys
  let rows := keys.map (fun k => (k,edges.count k,0))
  guard (rows.all (fun r => decide (r.1 < 2^256 ∧ r.2.1 < 2^32)))
  return rows

variable (db : Table) (roots keys : List Nat)

theorem edgeSupport (ok : walk db steps roots [] = some keys) (k : Nat) :
    0 < (incoming db roots keys).count k ↔ Reach db roots k := by
  obtain ⟨_,reach⟩ := reachableOnce db steps roots keys ok
  rw [List.count_pos_iff]
  simp only [incoming,List.mem_append,List.mem_flatMap]
  constructor
  · rintro (h|⟨j,hj,h⟩)
    · exact Reach.root k h
    cases e : db j with
    | none => simp [e] at h
    | some c => exact Reach.child j c k ((reach j).mp hj) e (by simpa [e] using h)
  · intro h
    cases h with
    | root _ hm => exact .inl hm
    | child j c _ r e hm => exact .inr ⟨j,(reach j).mpr r,by simpa [e] using hm⟩

theorem rowsExact (rows : List (Nat × Nat × Nat))
    (ok : ordinaryRows read steps roots = some rows) :
    (rows.map Prod.fst).Nodup ∧
    ∃ ks, walk (storageView read) steps roots [] = some ks ∧
      ∀ k c d, (k,c,d) ∈ rows ↔ Reach (storageView read) roots k ∧
        c = (incoming (storageView read) roots ks).count k ∧ d = 0 := by
  unfold ordinaryRows at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨ks,h,_,_,rfl⟩ := ok
  obtain ⟨nd,r⟩ := reachableOnce _ _ _ _ h
  refine ⟨by simpa [List.map_map,Function.comp_def] using nd,ks,h,?_⟩
  intro k c d
  simp [r,eq_comm]
  constructor
  · rintro ⟨_,hr,rfl,hc,hd⟩
    exact ⟨hr,hc,hd⟩
  · rintro ⟨hr,hc,hd⟩
    exact ⟨k,hr,rfl,hc,hd⟩

#guard ordinaryRows (fun k => if k == 1 then some ([],[2,2]) else some ([],[]))
  5 [1,1] == some [(2,2,0),(1,2,0)]
#guard ordinaryRows (fun _ => none) 1 [1] == none
#guard ordinaryRows (fun _ => some ([],[])) 2 [2^256] == none
theorem rowBounds (rows : List (Nat × Nat × Nat))
    (ok : ordinaryRows read steps roots = some rows)
    (k c d : Nat) (mem : (k,c,d) ∈ rows) :
    k < 2^256 ∧ 0 < c ∧ c < 2^32 ∧ d = 0 := by
  obtain ⟨_,ks,h,r⟩ := rowsExact read steps roots rows ok
  obtain ⟨reach,rfl,rfl⟩ := (r k c d).mp mem
  have pos := (edgeSupport steps (storageView read) roots ks h k).mpr reach
  unfold ordinaryRows at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨xs,hx,u,valid,rfl⟩ := ok
  simp [guard] at valid
  rw [h] at hx
  cases hx
  have bounds := valid k ((reachableOnce _ _ _ _ h).2 k |>.mpr reach)
  exact ⟨bounds.1,pos,bounds.2,rfl⟩


def bitWidth (n : Nat) := if n = 0 then 0 else n.log2 + 1

def sameBits (xs : Bits) := xs.all (· == xs.headD false)

def dictLabel (n : Nat) (xs : Bits) : Bits :=
  let m := xs.length
  let k := bitWidth n
  if sameBits xs ∧ 1 < m ∧ k < 2*m-1 then
    [true,true,xs.headD false] ++ wireBits k m
  else if k < m then [true,false] ++ wireBits k m ++ xs
  else [false] ++ List.replicate m true ++ [false] ++ xs

theorem labelCost (n : Nat) (xs : Bits) :
    (dictLabel n xs).length ≤ 2*xs.length+2 ∧
    (dictLabel n xs).length ≤ 2+bitWidth n+xs.length ∧
    (sameBits xs = true → (dictLabel n xs).length ≤ 3+bitWidth n) := by
  unfold dictLabel
  dsimp only
  split
  · simp only [List.length_append,List.length_cons,List.length_nil,wireLength]
    omega
  · split <;> simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_replicate,wireLength] <;> refine ⟨by omega,by omega,?_⟩ <;>
      intro h <;> simp_all <;> omega

inductive StatTrie where
  | leaf (bits : Bits)
  | fork (bits : Bits) (left right : StatTrie)

def StatTrie.nodes : StatTrie → List Bits
  | .leaf xs => [xs]
  | .fork xs l r => xs :: (l.nodes ++ r.nodes)

def StatTrie.leaves : StatTrie → Nat
  | .leaf _ => 1
  | .fork _ l r => l.leaves + r.leaves

theorem nodeCount (tree : StatTrie) : tree.nodes.length + 1 = 2 * tree.leaves := by
  induction tree <;> simp only [StatTrie.nodes,StatTrie.leaves,List.length_cons,
    List.length_append,List.length_nil] <;> omega

abbrev StatRow := Nat × Nat × Nat

/-- Input sorted by unsigned 256-bit key. The branch bit is implicit. -/
def buildTrie : Nat → Nat → List StatRow → Option StatTrie
  | 0, _, _ => none
  | _+1, _, [] => none
  | _+1, n, [(key,c,d)] =>
    some (.leaf (dictLabel n (wireBits n key) ++ wireBits 32 c ++ wireBits 2 d))
  | fuel+1, n, first::second::rest => do
    let rows := first::second::rest
    let last := (second::rest).getLast (by simp)
    let differing := bitWidth (first.1 ^^^ last.1)
    guard (0 < differing ∧ differing ≤ n)
    let index := differing - 1
    let common := (wireBits n first.1).take (n - differing)
    let (left,right) := rows.partition (fun r => !(r.1.testBit index))
    let l ← buildTrie fuel index left
    let r ← buildTrie fuel index right
    return .fork (dictLabel n common) l r

def trieNodes (read : Read) (steps : Nat) (roots : List Nat) : Option (List Bits) := do
  let rows ← ordinaryRows read steps roots
  if rows.isEmpty then return []
  let tree ← buildTrie 257 256 (rows.mergeSort (fun x y => x.1 ≤ y.1))
  return tree.nodes

#guard dictLabel 0 [] == [false,false]
#guard dictLabel 4 [true,true] == [false,true,true,false,true,true]
#guard dictLabel 3 [true,true] == [true,true,true,true,false]
#guard dictLabel 4 [true,false,true,false] == [true,false,true,false,false,true,false,true,false]
theorem leavesExact (fuel n : Nat) (rows : List StatRow) (tree : StatTrie)
    (ok : buildTrie fuel n rows = some tree) : tree.leaves = rows.length := by
  induction fuel generalizing n rows tree with
  | zero => simp [buildTrie] at ok
  | succ fuel ih =>
    match rows with
    | [] => simp [buildTrie] at ok
    | [_] =>
      simp [buildTrie] at ok
      subst tree
      rfl
    | x::y::ys =>
      simp only [buildTrie,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
      obtain ⟨_,_,l,hl,r,hr,rfl⟩ := ok
      rw [StatTrie.leaves,ih _ _ _ hl,ih _ _ _ hr]
      have total (p : StatRow → Bool) (xs : List StatRow) :
          (xs.partition p).1.length + (xs.partition p).2.length = xs.length := by
        simp only [List.partition_eq_filter_filter]
        induction xs with
        | nil => rfl
        | cons a as ih => cases h : p a <;> simp [h] <;> omega
      exact total _ _


def unaryLen : Bits → Option (Nat × Bits)
  | [] => none
  | false::tail => some (0,tail)
  | true::tail => (unaryLen tail).map (fun p => (p.1+1,p.2))

theorem unaryRound (n : Nat) (tail : Bits) :
    unaryLen (List.replicate n true ++ false::tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,unaryLen,ih]

def readLabel (n : Nat) (bits : Bits) : Option (Bits × Bits) := do
  let (m,rest,same) ← match bits with
    | false::tail => (unaryLen tail).map (fun p => (p.1,p.2,none))
    | true::false::tail => (takeWord (bitWidth n) tail).map (fun p => (p.1,p.2,none))
    | true::true::b::tail => (takeWord (bitWidth n) tail).map (fun p => (p.1,p.2,some b))
    | _ => none
  guard (m ≤ n)
  match same with
  | some b => return (List.replicate m b,rest)
  | none =>
    guard (m ≤ rest.length)
    return (rest.take m,rest.drop m)

theorem labelWord (n m : Nat) (tail : Bits) (bound : m < 2^n) :
    takeWord n (wireBits n m ++ tail) = some (m,tail) := by
  simp [takeWord,wireLength,wireRound n m bound]

theorem readEncoded (n : Nat) (xs tail : Bits) (fits : xs.length ≤ n) :
    readLabel n (dictLabel n xs ++ tail) = some (xs,tail) := by
  have bound : xs.length < 2^bitWidth n := by
    apply Nat.lt_of_le_of_lt fits
    by_cases h : n = 0
    · simp [h,bitWidth]
    · simpa [bitWidth,h] using (Nat.lt_log2_self (n := n))
  unfold dictLabel
  dsimp only
  split
  · rename_i h
    have eq : List.replicate xs.length (xs.headD false) = xs := by
      have h' := List.all_eq_true.mp h.1
      generalize xs.headD false = b at *
      clear h fits bound
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx : x = b := by simpa using h' x (by simp)
        simp [List.replicate_succ,hx,ih (fun y hy => h' y (by simp [hy]))]
    simp [readLabel,labelWord _ _ _ bound,fits,guard]
    simpa using eq
  · split <;> simp [readLabel,labelWord _ _ _ bound,fits,guard,unaryRound]

theorem encodedUnique (n : Nat) (xs ys a b : Bits)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n)
    (eq : dictLabel n xs ++ a = dictLabel n ys ++ b) : xs = ys ∧ a = b := by
  have h := readEncoded n xs a hx
  rw [eq,readEncoded n ys b hy] at h
  exact ⟨(congrArg Prod.fst (Option.some.inj h)).symm,
    (congrArg Prod.snd (Option.some.inj h)).symm⟩

#guard readLabel 0 [false,false,true] == some ([],[true])
#guard readLabel 1 [false,true,true,false,true,true] == none
#guard readLabel 2 [true,true,false,true,true] == none
#guard readLabel 2 [true,false,true,false,true] == none
#guard readLabel 2 [false,true] == none

inductive ParsedTrie where
  | leaf (label : Bits) (value : Nat × Nat)
  | fork (label : Bits) (left right : ParsedTrie)

def parseTrie : Nat → Nat → List Bits → Option (ParsedTrie × List Bits)
  | 0,_,_ => none
  | _+1,_,[] => none
  | fuel+1,n,node::rest => do
    let (xs,tail) ← readLabel n node
    guard (dictLabel n xs ++ tail == node)
    if xs.length == n then
      let (count,d) ← takeWord 32 tail
      let (depth,[]) ← takeWord 2 d | none
      return (.leaf xs (count,depth),rest)
    guard tail.isEmpty
    let next := n-xs.length-1
    let (l,more) ← parseTrie fuel next rest
    let (r,last) ← parseTrie fuel next more
    return (.fork xs l r,last)

def stripLabel (xs key : Bits) : Option Bits :=
  if key.take xs.length = xs then some (key.drop xs.length) else none

theorem stripIff (xs key tail : Bits) :
    stripLabel xs key = some tail ↔ key = xs ++ tail := by
  constructor
  · unfold stripLabel
    split
    · rename_i eq
      intro h
      rw [← Option.some.inj h]
      exact (by simpa only [eq] using (List.take_append_drop xs.length key).symm)
    · simp
  · rintro rfl
    simp [stripLabel]

def ParsedTrie.find : ParsedTrie → Bits → Option (Nat × Nat)
  | .leaf xs v,key => if key = xs then some v else none
  | .fork xs l r,key =>
    match stripLabel xs key with
    | some (false::tail) => l.find tail
    | some (true::tail) => r.find tail
    | _ => none

def ParsedTrie.path : ParsedTrie → Bits → Nat × Nat → Prop
  | .leaf xs v,key,w => key = xs ∧ v = w
  | .fork xs l r,key,w =>
    (∃ tail, key = xs ++ false::tail ∧ l.path tail w) ∨
    (∃ tail, key = xs ++ true::tail ∧ r.path tail w)

theorem lookupIff (t : ParsedTrie) (key : Bits) (w : Nat × Nat) :
    t.find key = some w ↔ t.path key w := by
  induction t generalizing key with
  | leaf xs v => simp [ParsedTrie.find,ParsedTrie.path]
  | fork xs l r il ir =>
    simp only [ParsedTrie.find,ParsedTrie.path,← stripIff]
    cases stripLabel xs key with
    | none => simp
    | some rest =>
      cases rest with
      | nil => simp
      | cons b tail => cases b <;> simp [il,ir]

theorem lookupMissing (t : ParsedTrie) (key : Bits) :
    t.find key = none ↔ ∀ w, ¬ t.path key w := by
  simp only [← lookupIff]
  cases t.find key <;> simp

theorem lookupUnique (t : ParsedTrie) (key : Bits) (x y : Nat × Nat)
    (hx : t.path key x) (hy : t.path key y) : x = y := by
  exact Option.some.inj (((lookupIff t key x).mpr hx).symm.trans ((lookupIff t key y).mpr hy))

#guard (ParsedTrie.fork [] (.leaf [] (2,0)) (.leaf [] (3,0))).find [false] == some (2,0)
#guard (ParsedTrie.fork [true] (.leaf [] (2,0)) (.leaf [] (3,0))).find [false,true] == none
inductive ParsedTrie.Valid : ParsedTrie → Nat → Prop where
  | leaf (xs : Bits) (c d : Nat) (hc : c < 2^32) (hd : d < 4) :
    Valid (.leaf xs (c,d)) xs.length
  | fork (xs : Bits) (l r : ParsedTrie) (n : Nat) (hl : Valid l n) (hr : Valid r n) :
    Valid (.fork xs l r) (xs.length + 1 + n)

def ParsedTrie.encode : ParsedTrie → Nat → List Bits
  | .leaf xs (c,d),n => [dictLabel n xs ++ (wireBits 32 c ++ wireBits 2 d)]
  | .fork xs l r,n =>
    let next := n-xs.length-1
    dictLabel n xs :: (l.encode next ++ r.encode next)

theorem parseEncoded (t : ParsedTrie) (n : Nat) (h : t.Valid n) (fuel : Nat)
    (enough : n < fuel) (rest : List Bits) :
    parseTrie fuel n (t.encode n ++ rest) = some (t,rest) := by
  induction h generalizing fuel rest with
  | leaf xs c d hc hd =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have last : takeWord 2 (wireBits 2 d) = some (d,[]) := by
        simpa using labelWord 2 d [] hd
      simp [ParsedTrie.encode,parseTrie,readEncoded _ _ _ (Nat.le_refl _),
        labelWord _ _ _ hc,last,guard]
  | fork xs l r m hl hr il ir =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have width : xs.length ≤ xs.length + 1 + m := by omega
      have shorter : xs.length ≠ xs.length + 1 + m := by omega
      have next : xs.length + 1 + m - xs.length - 1 = m := by omega
      have dec : readLabel (xs.length + 1 + m) (dictLabel (xs.length + 1 + m) xs) =
          some (xs,[]) := by simpa using readEncoded _ xs [] width
      simp [ParsedTrie.encode,parseTrie,dec,shorter,next,guard,
        il fuel (by omega),ir fuel (by omega)]


abbrev BitRow := Bits × Nat × Nat

def ParsedTrie.entries : ParsedTrie → List BitRow
  | .leaf xs v => [(xs,v)]
  | .fork xs l r =>
    l.entries.map (fun (k,v) => (xs ++ false::k,v)) ++
    r.entries.map (fun (k,v) => (xs ++ true::k,v))

theorem entriesIff (t : ParsedTrie) (k : Bits) (v : Nat × Nat) :
    (k,v) ∈ t.entries ↔ t.find k = some v := by
  rw [lookupIff]
  induction t generalizing k with
  | leaf xs w => simp [ParsedTrie.entries,ParsedTrie.path,eq_comm]
  | fork xs l r il ir =>
    simp only [ParsedTrie.entries,List.mem_append,List.mem_map,Prod.exists,Prod.mk.injEq,
      ParsedTrie.path]
    constructor
    · rintro (⟨a,b,c,h,e,eq⟩|⟨a,b,c,h,e,eq⟩)
      · exact .inl ⟨a,e.symm,(il a).mp (eq ▸ h)⟩
      · exact .inr ⟨a,e.symm,(ir a).mp (eq ▸ h)⟩
    · rintro (⟨a,e,h⟩|⟨a,e,h⟩)
      · exact .inl ⟨a,v.1,v.2,(il a).mpr h,e.symm,rfl⟩
      · exact .inr ⟨a,v.1,v.2,(ir a).mpr h,e.symm,rfl⟩

def keyRow (row : StatRow) : BitRow := (wireBits 256 row.1,row.2)

def bindRows (rows : List StatRow) (nodes : List Bits) : Option ParsedTrie := do
  guard (rows.all (fun r => decide (r.1 < 2^256)))
  let (t,[]) ← parseTrie 257 256 nodes | none
  guard (t.entries = (rows.mergeSort (fun a b => a.1 ≤ b.1)).map keyRow)
  return t

theorem boundLookup (rows : List StatRow) (nodes : List Bits) (t : ParsedTrie)
    (ok : bindRows rows nodes = some t) (k : Nat) (fits : k < 2^256) (v : Nat × Nat) :
    t.find (wireBits 256 k) = some v ↔ (k,v) ∈ rows := by
  unfold bindRows at ok
  simp [bind,pure,Option.bind_eq_some_iff,guard] at ok
  rw [← entriesIff]
  obtain ⟨width,a,b,_,h⟩ := ok
  cases b with
  | cons => contradiction
  | nil =>
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨he,rfl⟩ := h
    rw [he,List.mem_map]
    constructor
    · rintro ⟨⟨i,c,d⟩,hm,eq⟩
      rw [List.mem_mergeSort] at hm
      have hi : i < 2^256 := width i c d hm
      have same := congrArg (fun x : BitRow => wireNat x.1) eq
      simp only [keyRow,wireRound _ _ hi,wireRound _ _ fits] at same
      have hv : (c,d) = v := congrArg Prod.snd eq
      exact same ▸ hv ▸ hm
    · intro hm
      exact ⟨(k,v),List.mem_mergeSort.mpr hm,rfl⟩

def checkedBuild (rows : List StatRow) : Option (Option ParsedTrie) := do
  if rows.isEmpty then return none
  let tree ← buildTrie 257 256 (rows.mergeSort (fun a b => a.1 ≤ b.1))
  return some (← bindRows rows tree.nodes)

theorem checkedLookup (rows : List StatRow) (t : Option ParsedTrie)
    (ok : checkedBuild rows = some t) (k : Nat) (fits : k < 2^256) (v : Nat × Nat) :
    t.bind (fun x => x.find (wireBits 256 k)) = some v ↔ (k,v) ∈ rows := by
  unfold checkedBuild at ok
  split at ok
  · rename_i h
    simp at h
    subst rows
    cases ok
    simp
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨tree,_,x,h,rfl⟩ := ok
    exact boundLookup rows tree.nodes x h k fits v

theorem graphLookup (rows : List StatRow) (t : Option ParsedTrie)
    (input : ordinaryRows read steps roots = some rows) (ok : checkedBuild rows = some t) :
    ∃ ks, walk (storageView read) steps roots [] = some ks ∧
      ∀ k c d, k < 2^256 →
        (t.bind (fun x => x.find (wireBits 256 k)) = some (c,d) ↔
          Reach (storageView read) roots k ∧
          c = (incoming (storageView read) roots ks).count k ∧ d = 0) := by
  obtain ⟨_,ks,h,r⟩ := rowsExact read steps roots rows input
  exact ⟨ks,h,fun k c d fits => (checkedLookup rows t ok k fits (c,d)).trans (r k c d)⟩

#guard (checkedBuild []).isSome
#guard (checkedBuild [(2,1,0),(1,2,0)]).isSome
#guard (checkedBuild [(1,1,0),(1,2,0)]).isNone
#guard (checkedBuild [(2^256,1,0)]).isNone
#guard (checkedBuild [(1,2^32,0)]).isNone
#guard (checkedBuild [(1,1,4)]).isNone

def StrictKeys (xs : List StatRow) := xs.Pairwise (fun a b => a.1 < b.1)
def SharedHigh (n : Nat) (xs : List StatRow) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.1 >>> n = y.1 >>> n

theorem xorZero (x y : Nat) (h : x ^^^ y = 0) : x = y := by
  have e := congrArg (fun z => x ^^^ z) h
  simpa [← Nat.xor_assoc] using e.symm

theorem lastBound (x : StatRow) (xs : List StatRow) (s : StrictKeys (x::xs)) :
    ∀ y ∈ x::xs, y.1 ≤ ((x::xs).getLast (by simp)).1 := by
  induction xs generalizing x with
  | nil => simp
  | cons a as ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp s
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact Nat.le_of_lt (lt _ (List.getLast_mem (by simp)))
    · exact ih a sorted y h

theorem branchHigh (i : Nat) (xs : List StatRow) (shared : SharedHigh (i+1) xs)
    (b : Bool) : SharedHigh i (xs.filter (fun x => x.1.testBit i == b)) := by
  intro x hx y hy
  obtain ⟨mx,bx⟩ := List.mem_filter.mp hx
  obtain ⟨my,by'⟩ := List.mem_filter.mp hy
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero => simpa using (beq_iff_eq.mp bx).trans (beq_iff_eq.mp by').symm
  | succ j =>
    have eq := congrArg (fun z : Nat => z.testBit j) (shared x mx y my)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eq

theorem splitHigh (x y : StatRow) (ys : List StatRow) (n : Nat)
    (s : StrictKeys (x::y::ys)) (shared : SharedHigh n (x::y::ys)) :
    let z := (y::ys).getLast (by simp)
    let d := bitWidth (x.1 ^^^ z.1)
    0 < d ∧ d ≤ n ∧ x.1.testBit (d-1) ≠ z.1.testBit (d-1) ∧
      SharedHigh d (x::y::ys) := by
  let z := (y::ys).getLast (by simp)
  let w := x.1 ^^^ z.1
  have mz : z ∈ y::ys := List.getLast_mem _
  have lt : x.1 < z.1 := (List.pairwise_cons.mp s).1 z mz
  have nz : w ≠ 0 := fun e => (Nat.ne_of_lt lt) (xorZero _ _ e)
  have small : w < 2^n := by
    have h : w >>> n = 0 := by
      unfold w
      rw [Nat.shiftRight_xor_distrib,shared x (by simp) z (by simp [mz]),Nat.xor_self]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at h
    exact h.resolve_left (by simp)
  have range : x.1 >>> (w.log2+1) = z.1 >>> (w.log2+1) := by
    apply xorZero
    rw [← Nat.shiftRight_xor_distrib]
    exact Nat.shiftRight_eq_zero _ _ Nat.lt_log2_self
  have ne := Nat.testBit_log2 nz
  unfold w at ne
  rw [Nat.testBit_xor] at ne
  change 0 < bitWidth w ∧ bitWidth w ≤ n ∧ x.1.testBit (bitWidth w-1) ≠
    z.1.testBit (bitWidth w-1) ∧ SharedHigh (bitWidth w) (x::y::ys)
  rw [bitWidth,ite_eq_right nz,Nat.add_sub_cancel]
  refine ⟨by omega,(Nat.log2_lt nz).mpr small,?_,?_⟩
  · intro e
    simp [w,e] at ne
  · have inside (a : StatRow) (ha : a ∈ x::y::ys) :
        a.1 >>> (w.log2+1) = x.1 >>> (w.log2+1) := by
      have lo : x.1 ≤ a.1 := by
        rcases List.mem_cons.mp ha with rfl|h
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp s).1 a h)
      have hi : a.1 ≤ z.1 := lastBound x _ s a ha
      apply Nat.le_antisymm
      · rw [range,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right hi
      · simp only [Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right lo
    exact fun a ha b hb => (inside a ha).trans (inside b hb).symm

theorem buildTotal (fuel n : Nat) (xs : List StatRow)
    (enough : n < fuel) (nonempty : xs ≠ []) (s : StrictKeys xs)
    (shared : SharedHigh n xs) : ∃ tree, buildTrie fuel n xs = some tree := by
  induction fuel generalizing n xs with
  | zero => omega
  | succ fuel ih =>
    match xs with
    | [] => contradiction
    | [_] => exact ⟨_,rfl⟩
    | x::y::ys =>
      let z := (y::ys).getLast (by simp)
      let d := bitWidth (x.1 ^^^ z.1)
      let i := d-1
      obtain ⟨pos,le,ne,high⟩ := splitHigh x y ys n s shared
      change 0 < d at pos
      change d ≤ n at le
      change x.1.testBit i ≠ z.1.testBit i at ne
      change SharedHigh d _ at high
      have next : i+1 = d := by unfold i; omega
      rw [← next] at high
      have side (b : Bool) : ∃ tree, buildTrie fuel i
          ((x::y::ys).filter (fun a => a.1.testBit i == b)) = some tree := by
        apply ih _ _ (by omega) _ (List.Pairwise.filter _ s) (branchHigh i _ high b)
        have mz : z ∈ y::ys := List.getLast_mem _
        intro empty
        have absent (a : StatRow) (ha : a ∈ x::y::ys) : a.1.testBit i ≠ b := by
          intro e
          have mem : a ∈ (x::y::ys).filter (fun r => r.1.testBit i == b) :=
            List.mem_filter.mpr ⟨ha,by simp [e]⟩
          rw [empty] at mem
          contradiction
        have a := absent x (by simp)
        have c := absent z (by simp [mz])
        cases b <;> simp_all
      obtain ⟨l,hl⟩ := side false
      obtain ⟨r,hr⟩ := side true
      rw [buildTrie]
      simp only [List.partition_eq_filter_filter]
      simp at hl hr
      simp only [Function.comp_def,Bool.not_not]
      rw [hl,hr]
      unfold d z at pos le
      simp [guard,pos,le]

theorem build256 (rows : List StatRow) (nonempty : rows ≠ []) (s : StrictKeys rows)
    (fits : ∀ r ∈ rows, r.1 < 2^256) :
    ∃ tree, buildTrie 257 256 rows = some tree := by
  apply buildTotal _ _ _ (by decide) nonempty s
  intro x hx y hy
  rw [Nat.shiftRight_eq_zero _ _ (fits x hx),Nat.shiftRight_eq_zero _ _ (fits y hy)]


theorem wireSplit (n i x : Nat) (le : i ≤ n) :
    wireBits n x = wireBits (n-i) (x >>> i) ++ wireBits i x := by
  induction i generalizing n x with
  | zero => simp [wireBits]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [wireBits,ih n (x/2) (by omega),Nat.succ_sub_succ_eq_sub,wireBits]
      rw [show i+1 = 1+i by omega,Nat.shiftRight_add]
      simp [Nat.shiftRight_eq_div_pow,List.append_assoc]

theorem wireBranch (n i x y : Nat) (le : i < n)
    (high : x >>> (i+1) = y >>> (i+1)) :
    wireBits n y = (wireBits n x).take (n-(i+1)) ++ y.testBit i :: wireBits i y := by
  rw [wireSplit n (i+1) y le,wireSplit n (i+1) x le,high]
  have h := wireLength (n-(i+1)) (y >>> (i+1))
  have take := List.take_left (l₁ := wireBits (n-(i+1)) (y >>> (i+1))) (l₂ := wireBits (i+1) x)
  rw [h] at take
  rw [take]
  congr 1
  rw [wireSplit (i+1) i y (by omega)]
  simp [wireBits,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem orderedSplit (xs : List StatRow) (i : Nat)
    (s : StrictKeys xs) (high : SharedHigh (i+1) xs) :
    xs.filter (fun r => !r.1.testBit i) ++ xs.filter (fun r => r.1.testBit i) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp s
    have tail : SharedHigh (i+1) xs :=
      fun a ha b hb => high a (by simp [ha]) b (by simp [hb])
    have eq := ih sorted tail
    cases h : x.1.testBit i with
    | false => simp [h,eq]
    | true =>
      have empty : xs.filter (fun r => !r.1.testBit i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        have same := high x (by simp) a (by simp [ha])
        rw [Nat.shiftRight_add,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_eq_div_pow] at same
        have lo := Nat.div_le_div_right (c := 2^i) (Nat.le_of_lt (lt a ha))
        simp only [Nat.shiftRight_eq_div_pow] at same
        simp [Nat.testBit_eq_decide_div_mod_eq] at h ⊢
        omega
      simp [h,empty] at eq ⊢
      exact eq

def atWidth (n : Nat) (r : StatRow) : BitRow := (wireBits n r.1,r.2)
def fieldsFit (r : StatRow) := r.2.1 < 2^32 ∧ r.2.2 < 4

theorem buildImage (fuel n : Nat) (xs : List StatRow) (tree : StatTrie)
    (ok : buildTrie fuel n xs = some tree) (s : StrictKeys xs) (shared : SharedHigh n xs)
    (fits : ∀ a ∈ xs, fieldsFit a) :
    ∃ t : ParsedTrie, t.Valid n ∧ tree.nodes = t.encode n ∧ t.entries = xs.map (atWidth n) := by
  induction fuel generalizing n xs tree with
  | zero => simp [buildTrie] at ok
  | succ fuel ih =>
    match xs with
    | [] => simp [buildTrie] at ok
    | [(k,c,d)] =>
      simp [buildTrie] at ok
      subst tree
      obtain ⟨hc,hd⟩ := fits (k,c,d) (by simp)
      refine ⟨.leaf (wireBits n k) (c,d),?_,?_,rfl⟩
      · simpa [wireLength] using ParsedTrie.Valid.leaf (wireBits n k) c d hc hd
      · simp [StatTrie.nodes,ParsedTrie.encode]
    | x::y::ys =>
      let z := (y::ys).getLast (by simp)
      let d := bitWidth (x.1 ^^^ z.1)
      let i := d-1
      let rows := x::y::ys
      let common := (wireBits n x.1).take (n-d)
      obtain ⟨pos,le,_,high⟩ := splitHigh x y ys n s shared
      change 0 < d at pos
      change d ≤ n at le
      change SharedHigh d rows at high
      have next : i+1 = d := by unfold i; omega
      rw [← next] at high
      have len : common.length = n-d := by simp [common,wireLength]
      have side (b : Bool) (child : StatTrie)
          (built : buildTrie fuel i (rows.filter (fun a => a.1.testBit i == b)) = some child) :
          ∃ t : ParsedTrie, t.Valid i ∧ child.nodes = t.encode i ∧
            t.entries.map (fun (k,v) => (common ++ b::k,v)) =
              (rows.filter (fun a => a.1.testBit i == b)).map (atWidth n) := by
        obtain ⟨t,valid,enc,ent⟩ := ih _ _ _ built (List.Pairwise.filter _ s)
          (branchHigh i rows high b) (fun a ha => fits a (List.mem_filter.mp ha).1)
        refine ⟨t,valid,enc,?_⟩
        rw [ent,List.map_map]
        apply List.map_congr_left
        intro a ha
        obtain ⟨mem,bit⟩ := List.mem_filter.mp ha
        have split := wireBranch n i x.1 a.1 (by omega) (high x (by simp [rows]) a mem)
        rw [next,beq_iff_eq.mp bit] at split
        exact Prod.ext split.symm rfl
      simp only [buildTrie,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
        List.partition_eq_filter_filter,Function.comp_def,Bool.not_not] at ok
      obtain ⟨_,_,l,hl,r,hr,rfl⟩ := ok
      obtain ⟨lt,vl,el,ml⟩ := side false l (by simpa using hl)
      obtain ⟨rt,vr,er,mr⟩ := side true r (by simpa using hr)
      refine ⟨.fork common lt rt,?_,?_,?_⟩
      · have h := ParsedTrie.Valid.fork common lt rt i vl vr
        rw [show common.length + 1 + i = n by omega] at h
        exact h
      · rw [StatTrie.nodes,ParsedTrie.encode,el,er,show n-common.length-1 = i by omega]
      · rw [ParsedTrie.entries,ml,mr,← List.map_append]
        simp only [Bool.beq_eq_decide_eq]
        exact congrArg (List.map (atWidth n)) (by simpa using orderedSplit rows i s high)

theorem checkedTotal (rows : List StatRow) (unique : (rows.map Prod.fst).Nodup)
    (fits : ∀ a ∈ rows, a.1 < 2^256 ∧ fieldsFit a) :
    ∃ t, checkedBuild rows = some t := by
  by_cases empty : rows = []
  · subst rows
    exact ⟨none,rfl⟩
  let cmp := fun a b : StatRow => decide (a.1 ≤ b.1)
  let xs := rows.mergeSort cmp
  have perm := List.mergeSort_perm rows cmp
  have nd : (xs.map Prod.fst).Nodup := (perm.map Prod.fst).nodup_iff.mpr unique
  have sorted := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) rows
  have strict : StrictKeys xs := by
    unfold List.Nodup at nd
    rw [List.pairwise_map] at nd
    exact (sorted.and nd).imp (by simp [cmp]; intros; omega)
  have valid : ∀ a ∈ xs, a.1 < 2^256 ∧ fieldsFit a :=
    fun a ha => fits a (perm.mem_iff.mp ha)
  have ne : xs ≠ [] := by
    intro eq
    have h : xs.length = rows.length := perm.length_eq
    simp [eq] at h
    exact empty (List.length_eq_zero_iff.mp h.symm)
  obtain ⟨raw,h⟩ := build256 xs ne strict (fun a ha => (valid a ha).1)
  have high : SharedHigh 256 xs := by
    intro x hx y hy
    rw [Nat.shiftRight_eq_zero _ _ (valid x hx).1,Nat.shiftRight_eq_zero _ _ (valid y hy).1]
  obtain ⟨t,v,enc,ent⟩ := buildImage _ _ _ _ h strict high (fun a ha => (valid a ha).2)
  have parsed := parseEncoded t 256 v 257 (by decide) []
  rw [List.append_nil,← enc] at parsed
  have width : rows.all (fun r => decide (r.1 < 2^256)) = true :=
    List.all_eq_true.mpr (fun a ha => decide_eq_true (fits a ha).1)
  refine ⟨some t,?_⟩
  have cert : bindRows rows raw.nodes = some t := by
    unfold bindRows
    change t.entries = (rows.mergeSort cmp).map keyRow at ent
    simp only [width,guard,parsed,ent,cmp,bind,ite_true,pure,Option.bind]
  unfold checkedBuild
  simp only [List.isEmpty_eq_false_iff.mpr empty,Bool.false_eq_true,↓reduceIte]
  change buildTrie 257 256 (rows.mergeSort (fun a b => a.1 ≤ b.1)) = some raw at h
  simp [h,cert]


theorem ordinaryTotal (read : Read) (steps : Nat) (roots : List Nat) (rows : List StatRow)
    (input : ordinaryRows read steps roots = some rows) :
    ∃ t, checkedBuild rows = some t ∧
      ∀ k v, k < 2^256 → (t.bind (fun x => x.find (wireBits 256 k)) = some v ↔ (k,v) ∈ rows) := by
  obtain ⟨t,ok⟩ := checkedTotal rows (rowsExact read steps roots rows input).1 (by
    rintro ⟨k,c,d⟩ mem
    obtain ⟨hk,_,hc,rfl⟩ := rowBounds read steps roots rows input k c d mem
    exact ⟨hk,hc,by simp⟩)
  exact ⟨t,ok,fun k v h => checkedLookup rows t ok k h v⟩


/-- Level-zero ordinary cells. The digest function consumes the exact bit string
    of the byte-aligned representation. -/
def cellPad (xs : Bits) :=
  if xs.length % 8 = 0 then xs
  else xs ++ true :: List.replicate (7 - xs.length % 8) false

def cellHeader (refs : Nat) (xs : Bits) :=
  wireBits 8 refs ++ wireBits 8 (xs.length / 8 + (xs.length+7) / 8) ++ cellPad xs

abbrev CellResult := Nat × Nat

def forkInput (xs : Bits) (l r : CellResult) :=
  cellHeader 2 xs ++ wireBits 16 l.1 ++ wireBits 16 r.1 ++
    wireBits 256 l.2 ++ wireBits 256 r.2

def StatTrie.root (hash : Bits → Nat) : StatTrie → CellResult
  | .leaf xs => (0,hash (cellHeader 0 xs))
  | .fork xs l r =>
    let a := l.root hash
    let b := r.root hash
    (1 + max a.1 b.1,hash (forkInput xs a b))

def ParsedTrie.asCells : ParsedTrie → Nat → StatTrie
  | .leaf xs (c,d),n => .leaf (dictLabel n xs ++ (wireBits 32 c ++ wireBits 2 d))
  | .fork xs l r,n =>
    let next := n-xs.length-1
    .fork (dictLabel n xs) (l.asCells next) (r.asCells next)

theorem paddedSize (xs : Bits) : (cellPad xs).length = 8*((xs.length+7)/8) := by
  unfold cellPad
  split
  · omega
  · simp only [List.length_append,List.length_cons,List.length_replicate]
    omega

theorem forkSize (xs : Bits) (l r : CellResult) :
    (forkInput xs l r).length = 560 + 8*((xs.length+7)/8) := by
  simp only [forkInput,cellHeader,List.length_append,wireLength,paddedSize]
  omega

theorem cellsEncode (t : ParsedTrie) (n : Nat) : (t.asCells n).nodes = t.encode n := by
  induction t generalizing n with
  | leaf xs v => cases v; rfl
  | fork xs l r il ir => simp [ParsedTrie.asCells,StatTrie.nodes,ParsedTrie.encode,il,ir]

theorem rootDepth (hash : Bits → Nat) (t : ParsedTrie) (n : Nat) (valid : t.Valid n) :
    ((t.asCells n).root hash).1 ≤ n := by
  induction valid with
  | leaf => simp [ParsedTrie.asCells,StatTrie.root]
  | fork xs l r m _ _ il ir =>
    simp only [ParsedTrie.asCells,StatTrie.root,show xs.length+1+m-xs.length-1 = m by omega]
    omega

theorem nodeFits (t : ParsedTrie) (n : Nat) (valid : t.Valid n) (width : n ≤ 256)
    (xs : Bits) (mem : xs ∈ (t.asCells n).nodes) : xs.length ≤ 1023 := by
  induction valid with
  | leaf bits c d _ _ =>
    simp [ParsedTrie.asCells,StatTrie.nodes] at mem
    subst xs
    simp only [List.length_append,wireLength]
    have := (labelCost bits.length bits).1
    omega
  | fork bits l r m _ _ il ir =>
    simp only [ParsedTrie.asCells,StatTrie.nodes,List.mem_cons,List.mem_append,
      show bits.length+1+m-bits.length-1 = m by omega] at mem
    rcases mem with rfl|h|h
    · have := (labelCost (bits.length+1+m) bits).1
      omega
    · exact il (by omega) h
    · exact ir (by omega) h

#guard cellPad [false,true] == [false,true,true,false,false,false,false,false]
#guard cellHeader 0 [] == List.replicate 16 false
#guard forkInput [] (1,3) (2,4) == cellHeader 2 [] ++ wireBits 16 1 ++ wireBits 16 2 ++
  wireBits 256 3 ++ wireBits 256 4

/-- Bind the rebuilt field to the checked ordinary trie. An empty trie
    cannot supply a root when storage is required. -/
def storedRoot (hash : Bits → BitVec 256) (t : ParsedTrie) :=
  ((t.asCells 256).root (fun xs => (hash xs).toNat)).2

def matchesRebuild (hash : Bits → BitVec 256) (threshold count : Nat)
    (t : Option ParsedTrie) (next : Option Nat) : Bool :=
  if threshold ≤ count then t.isSome && next == t.map (storedRoot hash)
  else next.isNone

theorem matchesAbove {threshold count : Nat} (hash : Bits → BitVec 256) (t : Option ParsedTrie)
    (next : Option Nat) (h : threshold ≤ count) :
    matchesRebuild hash threshold count t next = true ↔
      ∃ x, t = some x ∧ next = some (storedRoot hash x) := by
  cases t <;> simp [matchesRebuild,h]

theorem matchesBelow {threshold count : Nat} (hash : Bits → BitVec 256) (t : Option ParsedTrie)
    (next : Option Nat) (h : count < threshold) :
    matchesRebuild hash threshold count t next = true ↔ next = none := by
  simp [matchesRebuild,Nat.not_le.mpr h]

theorem matchesPresence {threshold count : Nat} (hash : Bits → BitVec 256) (t : Option ParsedTrie)
    (next prior : Option Nat) (h : matchesRebuild hash threshold count t next = true) :
    dictionaryOK true false true threshold count prior next = true := by
  by_cases le : threshold ≤ count
  · obtain ⟨x,_,rfl⟩ := (matchesAbove hash t next le).mp h
    simp [dictionaryOK,le]
  · have := (matchesBelow hash t next (Nat.lt_of_not_le le)).mp h
    simp [dictionaryOK,le,this]

def verifyRebuild (hash : Bits → BitVec 256) (read : Read) (steps : Nat)
    (roots : List Nat) (threshold count : Nat) (next : Option Nat) : Option Bool := do
  let rows ← ordinaryRows read steps roots
  let t ← checkedBuild rows
  return matchesRebuild hash threshold count t next

theorem verifyAbove {threshold count : Nat} (hash : Bits → BitVec 256) (read : Read) (steps : Nat)
    (roots : List Nat) (next : Option Nat) (h : threshold ≤ count) :
    verifyRebuild hash read steps roots threshold count next = some true ↔
      ∃ rows x, ordinaryRows read steps roots = some rows ∧ checkedBuild rows = some (some x) ∧
        next = some (storedRoot hash x) := by
  simp [verifyRebuild,bind,pure,Option.bind_eq_some_iff,matchesAbove hash _ _ h]
  constructor
  · rintro ⟨rows,a,t,b,x,rfl,c⟩
    exact ⟨rows,a,x,b,c⟩
  · rintro ⟨rows,a,x,b,c⟩
    exact ⟨rows,a,some x,b,x,rfl,c⟩

/-- Strengthen the active-account check only on enabled ordinary rebuilds. -/
def checkOrdinary (hash : Bits → BitVec 256) (read : Read) (steps : Nat)
    (store master : Bool) (threshold : Nat) (p q : Payload) : Option Bool := do
  let ok ← checkOutput read steps store master threshold p q
  if !ok then return false
  let ((.active _ _ _ _ c _,_),prior) ← rawLayout p | none
  let ((.active _ _ _ _ d _,_),next) ← rawLayout q | none
  if store && !master && needsFull store master prior.isSome c p.2 q.2 then
    verifyRebuild hash read steps q.2 threshold d next
  else return true

theorem ordinaryOutput (hash : Bits → BitVec 256) (read : Read) (steps threshold : Nat)
    (p q : Payload) (x y : Bits) (i j k l m n d v : Nat)
    (hp : rawLayout p = some ((.active x i j k cells bits,old),prior))
    (hq : rawLayout q = some ((.active y l m n d v,new),next))
    (full : needsFull true false prior.isSome cells p.2 q.2 = true)
    (h : threshold ≤ d) :
    checkOrdinary hash read steps true false threshold p q = some true ↔
      checkOutput read steps true false threshold p q = some true ∧
      ∃ rows t, ordinaryRows read steps q.2 = some rows ∧ checkedBuild rows = some (some t) ∧
        next = some (storedRoot hash t) := by
  cases e : checkOutput read steps true false threshold p q with
  | none => simp [checkOrdinary,e]
  | some b => cases b <;> simp [checkOrdinary,e,hp,hq,full,verifyAbove hash read steps q.2 next h]

#guard !matchesRebuild (fun _ => 0) 26 26 none (some 0)
#guard matchesRebuild (fun _ => 0) 26 25 none none
#guard !matchesRebuild (fun _ => 7) 26 26 (some (.leaf (wireBits 256 0) (1,0))) (some 8)
#guard matchesRebuild (fun _ => 7) 26 26 (some (.leaf (wireBits 256 0) (1,0))) (some 7)

section
variable {hash : Bits → BitVec 256} {rd : Read} {fuel limitN : Nat}
  {p q : Payload} {x y : Bits} {i j k l m n d v c w u z : Nat} {before after : Option Nat}
  (hp : rawLayout p = some ((.active x i j k c w,u),before))
  (hq : rawLayout q = some ((.active y l m n d v,z),after))
  (counted : recount rd fuel u p.2 = some (c,w))
include hp hq counted

theorem ordinaryReuse (reuse : needsFull true false before.isSome c p.2 q.2 = false) :
    checkOrdinary hash rd fuel true false limitN p q = some true ↔
      recount rd fuel z q.2 = some (d,v) ∧ after = before := by
  have e := outputExact rd fuel c w true false u z limitN before after p q x y i j k l m n d v hp hq counted
  rw [reuse,reusedDictionary] at e
  rw [← e]
  cases a : checkOutput rd fuel true false limitN p q with
  | none => simp [checkOrdinary,a]
  | some b => cases b <;> simp [checkOrdinary,a,hp,hq,reuse]

variable (full : needsFull true false before.isSome c p.2 q.2 = true)
include full

theorem ordinaryBelow (small : d < limitN) :
    checkOrdinary hash rd fuel true false limitN p q = some true ↔
      recount rd fuel z q.2 = some (d,v) ∧ after = none ∧
        (ordinaryRows rd fuel q.2).isSome = true := by
  have e := outputExact rd fuel c w true false u z limitN before after p q x y i j k l m n d v hp hq counted
  rw [full] at e
  have r : checkOrdinary hash rd fuel true false limitN p q = some true ↔
      checkOutput rd fuel true false limitN p q = some true ∧
      verifyRebuild hash rd fuel q.2 limitN d after = some true := by
    cases a : checkOutput rd fuel true false limitN p q with
    | none => simp [checkOrdinary,a]
    | some b => cases b <;> simp [checkOrdinary,a,hp,hq,full]
  rw [r,e]
  cases a : ordinaryRows rd fuel q.2 with
  | none => simp [verifyRebuild,a]
  | some rows =>
    obtain ⟨t,b,_⟩ := ordinaryTotal rd fuel q.2 rows a
    cases after <;> simp [verifyRebuild,a,b,matchesRebuild,dictionaryOK,Nat.not_le.mpr small]

theorem ordinaryGraph (large : limitN ≤ d) :
    checkOrdinary hash rd fuel true false limitN p q = some true ↔
      recount rd fuel z q.2 = some (d,v) ∧
      ∃ rows t ks, ordinaryRows rd fuel q.2 = some rows ∧ checkedBuild rows = some (some t) ∧
        after = some (storedRoot hash t) ∧ walk (storageView rd) fuel q.2 [] = some ks ∧
        ∀ key refs depth, key < 2^256 →
          (t.find (wireBits 256 key) = some (refs,depth) ↔
            Reach (storageView rd) q.2 key ∧
            refs = (incoming (storageView rd) q.2 ks).count key ∧ depth = 0) := by
  rw [ordinaryOutput c w u z before after hash rd fuel limitN p q x y i j k l m n d v hp hq full large,
      outputExact rd fuel c w true false u z limitN before after p q x y i j k l m n d v hp hq counted,full]
  constructor
  · rintro ⟨⟨ok,_⟩,rows,t,a,b,h⟩
    obtain ⟨ks,s,f⟩ := graphLookup rd fuel q.2 rows (some t) a b
    exact ⟨ok,rows,t,ks,a,b,h,s,f⟩
  · rintro ⟨ok,rows,t,ks,a,b,h,_⟩
    exact ⟨⟨ok,by simp [dictionaryOK,h,large]⟩,rows,t,a,b,h⟩
end

/-- Storage policy for stable account kinds. Creation and removal require
    separate transition rules. Absence is the exact account_none cell. -/
def stableStorage (hash : Bits → BitVec 256) (read : Read) (steps : Nat)
    (store master : Bool) (threshold : Nat) (p q : Payload) : Option Bool :=
  if p = ([false],[]) ∨ q = ([false],[]) then
    some (p == ([false],[]) && q == ([false],[]))
  else checkOrdinary hash read steps store master threshold p q

variable (digest : Bits → BitVec 256)

theorem stableStorageIff (p q : Payload) :
    stableStorage digest read steps store master threshold p q = some true ↔
      (p = ([false],[]) ∧ q = ([false],[])) ∨
      checkOrdinary digest read steps store master threshold p q = some true := by
  by_cases a : p = ([false],[])
  · subst p
    simp [stableStorage,checkOrdinary,checkOutput,rawLayout]
  by_cases b : q = ([false],[])
  · subst q
    have e : rawLayout ([false],[]) = some ((.absent,0),none) := rfl
    cases h : rawLayout p with
    | none => simp [stableStorage,a,checkOrdinary,checkOutput,h]
    | some r => rcases r with ⟨⟨acc,n⟩,field⟩; cases acc <;> simp [stableStorage,a,checkOrdinary,checkOutput,h,e]
  simp [stableStorage,a,b]

def wrappedStorage (hash : Bits → BitVec 256) (read : Read) (steps : Nat)
    (store master : Bool) (threshold : Nat) (pre post : Payload) : Option Bool := do
  let a ← shard pre
  let b ← shard post
  let p ← read a.accountKey
  let q ← read b.accountKey
  stableStorage hash read steps store master threshold p q

def meteredStorage := do
  let ok ← metered read steps t limit requested id pre post special mc ps
  let storage ← wrappedStorage digest read steps store mc threshold pre post
  return ok && storage

theorem meteredStorageIff :
    meteredStorage read steps t limit requested id pre post special mc ps store threshold digest = some true ↔
      priced read steps t limit requested id pre post special mc ps = some true ∧
      usage read steps pre = some true ∧ usage read steps post = some true ∧
      wrappedStorage digest read steps store mc threshold pre post = some true := by
  simp [meteredStorage,bind,pure,Option.bind_eq_some_iff,meteredIff,and_assoc]

theorem wrappedStorageIff (s r : Shard) (p q : Payload)
    (a : shard pre = some s) (b : shard post = some r)
    (hp : read s.accountKey = some p) (hq : read r.accountKey = some q) :
    wrappedStorage digest read steps store master threshold pre post = some true ↔
      (p = ([false],[]) ∧ q = ([false],[])) ∨
      checkOrdinary digest read steps store master threshold p q = some true := by
  simp [wrappedStorage,a,b,hp,hq,stableStorageIff]

#guard stableStorage (fun _ => 0) (fun _ => none) 0 true false 26
  ([false],[]) ([false],[]) == some true
#guard stableStorage (fun _ => 0) (fun _ => none) 0 true false 26
  ([false],[]) ([false],[1]) == some false
#guard stableStorage (fun _ => 0) (fun _ => none) 0 true false 26
  ([false,false],[]) ([false],[]) == some false

/-- Replay from a fixed wrapper, threading each supplied successor into the
    next step. Sum the fees decoded from the transaction receipts. -/
def rentChain (read : Read) (steps : Nat) (t : Tariff) (limit requested special mc : Bool)
    (ps : List Period) (store : Bool) (threshold : Nat) (digest : Bits → BitVec 256) :
    Payload → List (Nat × Payload) → Payload → Option Nat
  | p,[],q => do
    if p ≠ q then none else pure ()
    let _ ← fromShard read p
    return 0
  | p,(k,m)::xs,q => do
    let .true ← meteredStorage read steps t limit requested k p m special mc ps store threshold digest | none
    let tx ← read k
    let h ← header tx
    let r ← receipt read limit requested h.description
    let rest ← rentChain read steps t limit requested special mc ps store threshold digest m xs q
    return r.storageFee + rest

local notation "runRent" => rentChain read steps t limit requested special mc ps store threshold digest

theorem rentChainSound (xs : List (Nat × Payload)) (total : Nat)
    (ok : runRent pre xs post = some total) :
    ∃ a b s u, fromShard read pre = some a ∧ fromShard read post = some b ∧
      shard pre = some s ∧ shard post = some u ∧ Chain read s (xs.map Prod.fst) u ∧
      a.balance = b.balance + total := by
  induction xs generalizing pre total with
  | nil =>
    simp [rentChain,bind,pure,Option.bind_eq_some_iff] at ok
    have same : pre = post := by
      by_cases h : pre = post
      · exact h
      · simp [h] at ok
    subst post
    simp at ok
    obtain ⟨⟨a,ha⟩,rfl⟩ := ok
    have e := ha
    simp [fromShard,bind,Option.bind_eq_some_iff] at e
    obtain ⟨s,hs,_⟩ := e
    exact ⟨a,a,s,s,ha,ha,hs,hs,.empty _,by simp⟩
  | cons entry xs ih =>
    obtain ⟨k,m⟩ := entry
    simp [rentChain,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨valid,_,tx,ht,h,hh,r,hr,rest,tail,rfl⟩ := ok
    have price := ((meteredStorageIff read steps t limit requested k pre m special mc ps store
      threshold digest).mp valid).1
    obtain ⟨v,a,x,y,z,ha,hx,hy,hz,fee⟩ :=
      pricedFields read steps t limit requested k pre m special mc ps price
    obtain ⟨a',b,x',y',ha',hb,hx',hy',debit⟩ :=
      pricedDebit read steps t limit requested k pre m special mc ps price
    obtain ⟨s,u,_,hs,hu,_,stepOK,_⟩ := checkedFields t read steps limit requested k pre m
      (accepted read steps t limit requested k pre m special v).1
    obtain ⟨b',c,u',w,hb',hc,hu',hw,chain,eq⟩ := ih m rest tail
    simp [ht] at hx hx'
    subst x x'
    simp [hh] at hy hy'
    subst y y'
    simp [hr] at hz
    subst z
    simp [ha] at ha'
    simp [hb] at hb'
    simp [hu] at hu'
    subst a' b' u'
    exact ⟨a,c,s,w,ha,hc,hs,hw,.cons stepOK chain,by omega⟩

theorem rentChainTime (xs : List (Nat × Payload)) (total : Nat)
    (ok : runRent pre xs post = some total) (nonempty : xs ≠ []) :
    ∃ s u, shard pre = some s ∧ shard post = some u ∧ lastTime s < lastTime u := by
  obtain ⟨_,_,s,u,_,_,hs,hu,chain,_⟩ :=
    rentChainSound read steps t limit requested pre post special mc ps store threshold digest xs total ok
  exact ⟨s,u,hs,hu,(chainTime read s u _ chain).2 (by simpa using nonempty)⟩

theorem rentChainUnique (xs ys : List (Nat × Payload)) (other : Payload) (x y : Nat)
    (left : runRent pre xs post = some x) (right : runRent pre ys other = some y)
    (ids : xs.map Prod.fst = ys.map Prod.fst) :
    shard post = shard other ∧ x = y := by
  obtain ⟨a,b,s,u,ha,hb,hs,hu,c,eq⟩ :=
    rentChainSound read steps t limit requested pre post special mc ps store threshold digest xs x left
  obtain ⟨a',b',s',u',ha',hb',hs',hu',c',eq'⟩ :=
    rentChainSound read steps t limit requested pre other special mc ps store threshold digest ys y right
  rw [hs] at hs'
  cases hs'
  rw [ids] at c
  have same := chainUnique read s u' u _ c c'
  subst u'
  have endEq : shard post = shard other := hu.trans hu'.symm
  unfold fromShard at hb hb'
  rw [endEq] at hb
  rw [hb] at hb'
  cases hb'
  rw [ha] at ha'
  cases ha'
  exact ⟨endEq,by omega⟩

structure BounceTotals where
  incoming : Nat
  returned : Nat
  forward : Nat
  fees : Nat
  deriving DecidableEq

/-- Read transaction amounts independently of acceptance. The remaining
    forwarding fee travels with the output and is separate from total fees. -/
def bounceTotals (read : Read) : List Nat → Option BounceTotals
  | [] => some ⟨0,0,0,0⟩
  | k::ks => do
    let tx ← read k
    let h ← header tx
    let (first,last) ← messages read h.messages
    let input ← getInternal first
    let output ← getInternal last
    let rest ← bounceTotals read ks
    return ⟨input.value.value + rest.incoming,output.value.value + rest.returned,
      output.fee.value + rest.forward,h.total + rest.fees⟩

theorem rentChainFlow (xs : List (Nat × Payload)) (total : Nat) (initial final : Account)
    (hp : fromShard read pre = some initial) (hq : fromShard read post = some final)
    (ok : runRent pre xs post = some total) :
    ∃ f, bounceTotals read (xs.map Prod.fst) = some f ∧
      initial.balance + f.incoming = final.balance + f.returned + f.forward + f.fees := by
  induction xs generalizing pre initial total with
  | nil =>
    have same : pre = post := by
      by_cases h : pre = post
      · exact h
      · simp [rentChain,h] at ok
    subst post
    rw [hp] at hq
    cases hq
    exact ⟨⟨0,0,0,0⟩,rfl,by simp⟩
  | cons entry xs ih =>
    obtain ⟨k,m⟩ := entry
    simp [rentChain,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨valid,_,_,_,_,_,_,_,rest,tail,rfl⟩ := ok
    have price := ((meteredStorageIff read steps t limit requested k pre m special mc ps store
      threshold digest).mp valid).1
    have verified := (pricedFields read steps t limit requested k pre m special mc ps price).1
    obtain ⟨tx,h,first,last,input,output,a,b,ht,hh,hm,hi,ho,ha,hb,eq⟩ :=
      conserved read steps t limit requested k pre m special verified
    rw [hp] at ha
    cases ha
    obtain ⟨f,hf,balance⟩ := ih m rest b hb tail
    refine ⟨⟨input.value.value + f.incoming,output.value.value + f.returned,
      output.fee.value + f.forward,h.total + f.fees⟩,?_,?_⟩
    · simp [bounceTotals,ht,hh,hm,hi,ho,hf]
    · dsimp
      omega

theorem rentChainSettlement (xs : List (Nat × Payload)) (total : Nat)
    (ok : runRent pre xs post = some total) :
    ∃ f, bounceTotals read (xs.map Prod.fst) = some f ∧
      f.incoming + total = f.returned + f.forward + f.fees := by
  obtain ⟨a,b,_,_,ha,hb,_,_,_,debit⟩ :=
    rentChainSound read steps t limit requested pre post special mc ps store threshold digest xs total ok
  obtain ⟨f,hf,balance⟩ :=
    rentChainFlow read steps t limit requested pre post special mc ps store threshold digest xs total a b ha hb ok
  exact ⟨f,hf,by omega⟩

theorem bounceTotalsAppend (xs ys : List Nat) (f g : BounceTotals)
    (left : bounceTotals read xs = some f) (right : bounceTotals read ys = some g) :
    bounceTotals read (xs ++ ys) = some
      ⟨f.incoming + g.incoming,f.returned + g.returned,f.forward + g.forward,f.fees + g.fees⟩ := by
  induction xs generalizing f with
  | nil =>
    simp [bounceTotals] at left
    subst f
    simpa using right
  | cons k ks ih =>
    simp [bounceTotals,bind,pure,Option.bind_eq_some_iff] at left
    obtain ⟨txB,txR,ht,h,hh,fB,fR,lB,lR,hm,input,hi,output,ho,r,hr,rfl⟩ := left
    simp [bounceTotals,ht,hh,hm,hi,ho,ih r hr,Nat.add_assoc]

def messageKeys (read : Read) (id : Nat) : Option (Nat × Nat) := do
  let ([true,true],[src,dict]) ← read id | none
  let (label,[dst]) ← read dict | none
  guard (zeroKey label)
  return (src,dst)

theorem messageKeysExact (first last : Payload)
    (ok : messages read id = some (first,last)) :
    ∃ src dst, messageKeys read id = some (src,dst) ∧ read src = some first ∧ read dst = some last := by
  simp [messages,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨a,b,h,rest⟩ := ok
  split at rest <;> try contradiction
  rename_i src dict shape
  cases shape
  simp [Option.bind_eq_some_iff] at rest
  obtain ⟨lab,refs,d,e⟩ := rest
  split at e <;> try contradiction
  rename_i label dst shape
  cases shape
  simp [guard,Option.bind_eq_some_iff] at e
  exact ⟨src,dst,by simp [messageKeys,h,d,guard,e.1],e.2⟩

structure PendingBounce where
  tx : Nat
  sourceKey : Nat
  outputKey : Nat
  value : Nat
  remaining : Nat
  created : Nat
  deriving DecidableEq

def pendingBounces (read : Read) : List Nat → Option (List PendingBounce)
  | [] => some []
  | k::ks => do
    let tx ← read k
    let h ← header tx
    let (src,dst) ← messageKeys read h.messages
    let payload ← read dst
    let output ← getInternal payload
    let rest ← pendingBounces read ks
    return ⟨k,src,dst,output.value.value,output.fee.value,wireNat (output.created.take 64)⟩ :: rest

theorem pendingExact (ids : List Nat) (f : BounceTotals)
    (ok : bounceTotals read ids = some f) :
    ∃ rows, pendingBounces read ids = some rows ∧ rows.map PendingBounce.tx = ids ∧
      (rows.map PendingBounce.value).sum = f.returned ∧
      (rows.map PendingBounce.remaining).sum = f.forward := by
  induction ids generalizing f with
  | nil =>
    simp [bounceTotals] at ok
    subst f
    exact ⟨[],rfl,rfl,rfl,rfl⟩
  | cons k ks ih =>
    simp [bounceTotals,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨txB,txR,ht,h,hh,fB,fR,lB,lR,hm,input,hi,output,ho,r,hr,rfl⟩ := ok
    obtain ⟨src,dst,hk,_,hd⟩ := messageKeysExact read h.messages _ _ hm
    obtain ⟨rows,hp,order,v,w⟩ := ih r hr
    refine ⟨⟨k,src,dst,output.value.value,output.fee.value,wireNat (output.created.take 64)⟩ :: rows,?_⟩
    simp [pendingBounces,ht,hh,hk,hd,ho,hp,order,v,w]

theorem pendingFunds (xs : List (Nat × Payload)) (total : Nat)
    (ok : runRent pre xs post = some total) :
    ∃ f rows, bounceTotals read (xs.map Prod.fst) = some f ∧
      pendingBounces read (xs.map Prod.fst) = some rows ∧ rows.map PendingBounce.tx = xs.map Prod.fst ∧
      f.incoming + total = (rows.map PendingBounce.value).sum +
        (rows.map PendingBounce.remaining).sum + f.fees := by
  obtain ⟨f,hf,eq⟩ :=
    rentChainSettlement read steps t limit requested pre post special mc ps store threshold digest xs total ok
  obtain ⟨rows,hp,order,v,w⟩ := pendingExact read _ f hf
  exact ⟨f,rows,hf,hp,order,by rw [v,w,eq]⟩

theorem pendingBound (ids : List Nat) (rows : List PendingBounce)
    (ok : pendingBounces read ids = some rows) (p : PendingBounce) (mem : p ∈ rows) :
    ∃ tx h payload output, read p.tx = some tx ∧ header tx = some h ∧
      messageKeys read h.messages = some (p.sourceKey,p.outputKey) ∧
      read p.outputKey = some payload ∧ getInternal payload = some output ∧
      p.value = output.value.value ∧ p.remaining = output.fee.value ∧
      p.created = wireNat (output.created.take 64) := by
  induction ids generalizing rows with
  | nil => simp [pendingBounces] at ok; subst rows; contradiction
  | cons k ks ih =>
    simp [pendingBounces,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨txB,txR,ht,h,hh,src,dst,hk,bits,refs,hd,out,ho,rest,hr,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,_,_,_,ht,hh,hk,hd,ho,rfl,rfl,rfl⟩
    · exact ih rest hr tail

/-- Version one with regular intermediate addresses. The route is supplied
    by the caller. Each regular address is a zero tag and seven bits. -/
def regularFee (cur hop : Nat) (xs : Bits) : Option Nat := do
  guard (cur ≤ 96 ∧ hop ≤ 96)
  let (4,a) ← takeWord 4 xs | none
  let (i,b) ← takeWord 8 a
  let (j,c) ← takeWord 8 b
  guard (i = cur ∧ j = hop)
  let (fee,[]) ← getAmount c | none
  return fee.value

theorem regularRound (cur hop : Nat) (fee : Amount) (a : cur ≤ 96) (b : hop ≤ 96)
    (valid : fee.valid) :
    regularFee cur hop (wireBits 4 4 ++ wireBits 8 cur ++ wireBits 8 hop ++ putAmount fee) =
      some fee.value := by
  have h := amountRound fee [] valid
  simp only [List.append_nil] at h
  simp [regularFee,guard,a,b,List.append_assoc,labelWord 4 4 _ (by decide),
    labelWord 8 cur _ (by omega),labelWord 8 hop _ (by omega),h]

def enqueued (read : Read) (cur hop : Nat) (p : PendingBounce) (key : Nat) : Option Bool := do
  let (bits,[env]) ← read key | none
  let (data,[msg]) ← read env | none
  let fee ← regularFee cur hop data
  return bits.length == 64 && wireNat bits == p.created &&
    msg == p.outputKey && fee == p.remaining

theorem enqueuedExact (cur hop : Nat) (p : PendingBounce) (key : Nat) :
    enqueued read cur hop p key = some true ↔
      ∃ bits env data, read key = some (bits,[env]) ∧ read env = some (data,[p.outputKey]) ∧
        regularFee cur hop data = some p.remaining ∧ bits.length = 64 ∧ wireNat bits = p.created := by
  constructor
  · intro ok
    simp [enqueued,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨bits,refs,h,r⟩ := ok
    split at r <;> try contradiction
    rename_i bits' env shape
    cases shape
    simp [Option.bind_eq_some_iff] at r
    obtain ⟨data,keys,g,s⟩ := r
    split at s <;> try contradiction
    rename_i data' msg shape
    cases shape
    simp [Option.bind_eq_some_iff] at s
    rw [s.2.2] at g
    exact ⟨bits,env,data,h,g,s.1,s.2.1⟩
  · rintro ⟨bits,env,data,h,g,f,n,t⟩
    simp [enqueued,h,g,f,n,t]

def queueBatch (read : Read) (cur hop : Nat) : List PendingBounce → List Nat → Bool
  | [],[] => true
  | p::ps,k::ks => enqueued read cur hop p k == some true && queueBatch read cur hop ps ks
  | _,_ => false

theorem queueBatchExact (cur hop : Nat) (rows : List PendingBounce) (keys : List Nat) :
    queueBatch read cur hop rows keys = true ↔
      rows.length = keys.length ∧
        ∀ p k, (p,k) ∈ rows.zip keys → enqueued read cur hop p k = some true := by
  induction rows generalizing keys with
  | nil => cases keys <;> simp [queueBatch]
  | cons x xs ih =>
    cases keys with
    | nil => simp [queueBatch]
    | cons y ys =>
      simp [queueBatch,ih]
      grind

theorem enqueuedUnique (cur hop : Nat) (p q : PendingBounce) (key : Nat)
    (a : enqueued read cur hop p key = some true) (b : enqueued read cur hop q key = some true) :
    p.outputKey = q.outputKey ∧ p.created = q.created ∧ p.remaining = q.remaining := by
  obtain ⟨bits,env,data,h,g,f,_,t⟩ := (enqueuedExact read cur hop p key).mp a
  obtain ⟨bits',env',data',h',g',f',_,t'⟩ := (enqueuedExact read cur hop q key).mp b
  grind

/-- A path in a nonempty HashmapAug node. Augmentation words are skipped
    here. The leaf contains an inline EnqueuedMsg after its 64-bit word. -/
inductive QueuePath (table : Read) : Nat → Bits → Payload → Prop where
  | leaf {node bits refs key aug value} :
      table node = some (bits,refs) →
      readLabel key.length bits = some (key,aug ++ value) →
      aug.length = 64 → QueuePath table node key (value,refs)
  | fork {node bits left right label aug bit tail value} :
      table node = some (bits,[left,right]) →
      readLabel (label ++ bit::tail).length bits = some (label,aug) →
      aug.length = 64 → QueuePath table (if bit then right else left) tail value →
      QueuePath table node (label ++ bit::tail) value

def queueFind (table : Read) : Nat → Nat → Bits → Option Payload
  | 0,_,_ => none
  | fuel+1,node,key => do
    let (bits,refs) ← table node
    let (label,rest) ← readLabel key.length bits
    guard (key.take label.length = label)
    match key.drop label.length with
    | [] =>
      guard (64 ≤ rest.length)
      return (rest.drop 64,refs)
    | bit::tail =>
      let [left,right] := refs | none
      guard (rest.length = 64)
      queueFind table fuel (if bit then right else left) tail

theorem queuePathComplete {node : Nat} {key : Bits} {value : Payload}
    (path : QueuePath read node key value) (fuel : Nat) (enough : key.length < fuel) :
    queueFind read fuel node key = some value := by
  induction path generalizing fuel with
  | leaf h l a =>
    cases fuel with
    | zero => omega
    | succ n => simp [queueFind,h,l,guard,← a]
  | fork h l a child ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp at enough
      simp at l
      simp [queueFind,h,l,guard,a,ih n (by omega)]

theorem queuePathSound (fuel node : Nat) (key : Bits) (value : Payload)
    (ok : queueFind read fuel node key = some value) : QueuePath read node key value := by
  induction fuel generalizing node key with
  | zero => simp [queueFind] at ok
  | succ n ih =>
    simp [queueFind,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨bits,refs,h,label,rest,l,g,r⟩ := ok
    have pref : key.take label.length = label := by simpa [guard] using g
    have joined := List.take_append_drop label.length key
    rw [pref] at joined
    cases e : key.drop label.length with
    | nil =>
      rw [e,List.append_nil] at joined
      subst key
      simp [guard,Option.bind_eq_some_iff] at r
      rw [← r.2]
      exact .leaf (aug := rest.take 64) h (by simpa using l) (by simp [r.1])
    | cons bit tail =>
      rw [e] at joined
      rw [e] at r
      simp [guard] at r
      split at r <;> try contradiction
      simp [Option.bind_eq_some_iff] at r
      subst key
      exact .fork h l r.1 (ih _ _ r.2)

def queueMember (table : Read) (wrapper : Nat) (key : Bits) (value : Payload) : Bool :=
  match table wrapper with
  | some (true::aug,[root]) =>
    key.length == 352 && aug.length == 64 && queueFind table 353 root key == some value
  | _ => false

theorem queueMemberExact (wrapper root : Nat) (aug key : Bits) (value : Payload)
    (h : read wrapper = some (true::aug,[root])) :
    queueMember read wrapper key value = true ↔
      key.length = 352 ∧ aug.length = 64 ∧ QueuePath read root key value := by
  simp [queueMember,h,and_assoc]
  intro n _
  exact ⟨queuePathSound read _ _ _ _,fun path => queuePathComplete read path 353 (by omega)⟩

theorem queuePathUnique (node : Nat) (key : Bits) (x y : Payload)
    (a : QueuePath read node key x) (b : QueuePath read node key y) : x = y := by
  have f := queuePathComplete read a (key.length+1) (by omega)
  have g := queuePathComplete read b (key.length+1) (by omega)
  exact Option.some.inj (f.symm.trans g)

/-- Fresh v1 regular envelopes carry no emitted_lt override. -/
def queueCreated (table : Read) (env : Nat) : Option Nat := do
  let (bits,[msg]) ← table env | none
  let (4,a) ← takeWord 4 bits | none
  let (cur,b) ← takeWord 8 a
  let (hop,_) ← takeWord 8 b
  let _ ← regularFee cur hop bits
  let payload ← table msg
  let output ← getInternal payload
  return wireNat (output.created.take 64)

structure QueueTimes where
  earliest : Nat
  times : List Nat
  deriving DecidableEq

def QueueTimes.exactMin (q : QueueTimes) :=
  q.earliest ∈ q.times ∧ ∀ t ∈ q.times, q.earliest ≤ t

def combineTimes (l r : QueueTimes) : QueueTimes :=
  ⟨min l.earliest r.earliest,l.times ++ r.times⟩

theorem combineMin (l r : QueueTimes) (hl : l.exactMin) (hr : r.exactMin) :
    (combineTimes l r).exactMin := by
  unfold QueueTimes.exactMin at *
  simp only [combineTimes,List.mem_append]
  constructor
  · rcases Nat.le_total l.earliest r.earliest with h | h
    · exact Or.inl (by rw [Nat.min_eq_left h]; exact hl.1)
    · exact Or.inr (by rw [Nat.min_eq_right h]; exact hr.1)
  · rintro t (a | b)
    · exact Nat.le_trans (Nat.min_le_left _ _) (hl.2 t a)
    · exact Nat.le_trans (Nat.min_le_right _ _) (hr.2 t b)

def queueTimes (table : Read) : Nat → Nat → Nat → Option QueueTimes
  | 0,_,_ => none
  | fuel+1,n,node => do
    let (bits,refs) ← table node
    let (label,rest) ← readLabel n bits
    let (extra,tail) ← takeWord 64 rest
    if label.length = n then
      let [env] := refs | none
      guard (tail.length = 64)
      let t ← queueCreated table env
      guard (extra = t)
      return ⟨t,[t]⟩
    else
      let [left,right] := refs | none
      guard (label.length < n ∧ tail = [])
      let l ← queueTimes table fuel (n-label.length-1) left
      let r ← queueTimes table fuel (n-label.length-1) right
      let q := combineTimes l r
      guard (extra = q.earliest)
      return q

theorem queueTimesMin (fuel n node : Nat) (q : QueueTimes)
    (ok : queueTimes read fuel n node = some q) : q.exactMin := by
  induction fuel generalizing n node q with
  | zero => simp [queueTimes] at ok
  | succ fuel ih =>
    simp [queueTimes,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨bits,refs,h,label,rest,l,extra,tail,e,r⟩ := ok
    split at r
    · split at r <;> try contradiction
      simp [Option.bind_eq_some_iff,guard] at r
      obtain ⟨_,t,_,_,rfl⟩ := r
      simp [QueueTimes.exactMin]
    · split at r <;> try contradiction
      simp [Option.bind_eq_some_iff,guard] at r
      obtain ⟨_,a,ha,b,hb,_,rfl⟩ := r
      exact combineMin a b (ih _ _ a ha) (ih _ _ b hb)

def queueMinimum (table : Read) (wrapper : Nat) : Option QueueTimes := do
  let (true::aug,[root]) ← table wrapper | none
  guard (aug.length = 64)
  let q ← queueTimes table 353 352 root
  guard (wireNat aug = q.earliest)
  return q

theorem wrapperMinimum (wrapper root : Nat) (aug : Bits) (q : QueueTimes)
    (h : read wrapper = some (true::aug,[root])) :
    queueMinimum read wrapper = some q ↔
      aug.length = 64 ∧ queueTimes read 353 352 root = some q ∧ wireNat aug = q.earliest := by
  simp [queueMinimum,h,bind,pure,guard,Option.bind_eq_some_iff]

theorem minimumWitness (wrapper : Nat) (q : QueueTimes)
    (ok : queueMinimum read wrapper = some q) : q.exactMin := by
  simp [queueMinimum,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨bits,refs,h,r⟩ := ok
  split at r <;> try contradiction
  simp [Option.bind_eq_some_iff] at r
  exact queueTimesMin read _ _ _ q r.2.1

theorem pathTime {node : Nat} {key : Bits} {value : Payload}
    (path : QueuePath read node key value) (fuel : Nat) (q : QueueTimes)
    (ok : queueTimes read fuel key.length node = some q) :
    ∃ env t, value.2 = [env] ∧ queueCreated read env = some t ∧ t ∈ q.times := by
  induction path generalizing fuel q with
  | @leaf node bits refs key aug value h l a =>
    cases fuel with
    | zero => simp [queueTimes] at ok
    | succ fuel =>
      have cut : takeWord 64 (aug ++ value) = some (wireNat aug,value) := by
        rw [← a]
        simp [takeWord]
      simp [queueTimes,h,l,cut,bind,pure] at ok
      split at ok <;> try contradiction
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,t,ht,_,rfl⟩ := ok
      exact ⟨_,t,rfl,ht,by simp⟩
  | @fork node bits left right label aug bit tail value h l a child ih =>
    cases fuel with
    | zero => simp [queueTimes] at ok
    | succ fuel =>
      have cut : takeWord 64 aug = some (wireNat aug,[]) := by
        rw [← a]
        simp [takeWord]
      have size : label.length < (label ++ bit::tail).length := by simp
      have width : (label ++ bit::tail).length - label.length - 1 = tail.length := by simp
      simp only [queueTimes,h,l,cut,ite_eq_right (Nat.ne_of_lt size),width,bind,pure,Option.bind_some] at ok
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨x,hx,y,hy,_,rfl⟩ := ok
      cases bit
      · obtain ⟨env,t,ref,ht,mem⟩ := ih fuel x hx
        exact ⟨env,t,ref,ht,List.mem_append_left _ mem⟩
      · obtain ⟨env,t,ref,ht,mem⟩ := ih fuel y hy
        exact ⟨env,t,ref,ht,List.mem_append_right _ mem⟩

theorem timePath (fuel n node : Nat) (q : QueueTimes) (t : Nat)
    (ok : queueTimes read fuel n node = some q) (mem : t ∈ q.times) :
    ∃ key bits env, key.length = n ∧ QueuePath read node key (bits,[env]) ∧
      queueCreated read env = some t := by
  induction fuel generalizing n node q with
  | zero => simp [queueTimes] at ok
  | succ fuel ih =>
    simp [queueTimes,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨bits,refs,h,label,rest,l,extra,tail,e,r⟩ := ok
    unfold takeWord at e
    split at e <;> try contradiction
    rename_i enough
    cases e
    have len : (rest.take 64).length = 64 := by simp [enough]
    split at r
    · rename_i size
      split at r <;> try contradiction
      simp [Option.bind_eq_some_iff,guard] at r
      obtain ⟨_,u,hu,_,rfl⟩ := r
      simp at mem
      rw [mem]
      subst n
      exact ⟨label,rest.drop 64,_,rfl,.leaf h (by simpa using l) len,hu⟩
    · split at r <;> try contradiction
      simp [Option.bind_eq_some_iff,guard] at r
      obtain ⟨⟨small,empty⟩,a,ha,b,hb,_,rfl⟩ := r
      have width : rest.length = 64 := by omega
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨key,v,env,hk,path,created⟩ := ih _ _ a ha left
        have size : (label ++ false::key).length = n := by simp; omega
        exact ⟨_,v,env,size,.fork h (by rw [size]; exact l) width path,created⟩
      · obtain ⟨key,v,env,hk,path,created⟩ := ih _ _ b hb right
        have size : (label ++ true::key).length = n := by simp; omega
        exact ⟨_,v,env,size,.fork h (by rw [size]; exact l) width path,created⟩

theorem earliestMember (wrapper root : Nat) (aug : Bits) (q : QueueTimes)
    (h : read wrapper = some (true::aug,[root])) (ok : queueMinimum read wrapper = some q) :
    ∃ key bits env, queueMember read wrapper key (bits,[env]) = true ∧
      queueCreated read env = some q.earliest := by
  obtain ⟨width,scan,_⟩ := (wrapperMinimum read wrapper root aug q h).mp ok
  obtain ⟨key,bits,env,n,path,created⟩ :=
    timePath read _ _ _ q _ scan (minimumWitness read wrapper q ok).1
  exact ⟨key,bits,env,(queueMemberExact read wrapper root aug key _ h).mpr ⟨n,width,path⟩,created⟩

theorem memberBound (wrapper root : Nat) (aug key bits : Bits) (env : Nat) (q : QueueTimes)
    (h : read wrapper = some (true::aug,[root])) (ok : queueMinimum read wrapper = some q)
    (member : queueMember read wrapper key (bits,[env]) = true) :
    ∃ t, queueCreated read env = some t ∧ q.earliest ≤ t := by
  obtain ⟨n,_,path⟩ := (queueMemberExact read wrapper root aug key _ h).mp member
  have scan := ((wrapperMinimum read wrapper root aug q h).mp ok).2.1
  rw [← n] at scan
  obtain ⟨e,t,ref,created,mem⟩ := pathTime read path _ q scan
  simp at ref
  subst e
  exact ⟨t,created,(minimumWitness read wrapper q ok).2 t mem⟩

def queueSummary (table : Read) (wrapper : Nat) : Option QueueTimes :=
  if table wrapper = some (List.replicate 65 false,[]) then some ⟨0,[]⟩
  else queueMinimum table wrapper

theorem emptySummary (wrapper : Nat) (t : Nat) :
    queueSummary read wrapper = some ⟨t,[]⟩ ↔
      read wrapper = some (List.replicate 65 false,[]) ∧ t = 0 := by
  unfold queueSummary
  split
  · rename_i h
    simp [h,eq_comm]
  · rename_i h
    simp only [h,false_and,iff_false]
    intro bad
    exact List.not_mem_nil (minimumWitness read wrapper _ bad).1

abbrev QueueRow := Bits × Payload

def prependEdge (label : Bits) (bit : Bool) (row : QueueRow) : QueueRow :=
  (label ++ bit::row.1,row.2)

def queueRows (table : Read) : Nat → Nat → Nat → Option (List QueueRow)
  | 0,_,_ => none
  | fuel+1,n,node => do
    let (bits,refs) ← table node
    let (label,rest) ← readLabel n bits
    if label.length = n then
      guard (64 ≤ rest.length)
      return [(label,rest.drop 64,refs)]
    else
      let [left,right] := refs | none
      guard (label.length < n ∧ rest.length = 64)
      let a ← queueRows table fuel (n-label.length-1) left
      let b ← queueRows table fuel (n-label.length-1) right
      return a.map (prependEdge label false) ++ b.map (prependEdge label true)

theorem pathInRows {node : Nat} {key : Bits} {value : Payload}
    (path : QueuePath read node key value) (fuel : Nat) (rows : List QueueRow)
    (ok : queueRows read fuel key.length node = some rows) : (key,value) ∈ rows := by
  induction path generalizing fuel rows with
  | leaf h l a =>
    cases fuel with
    | zero => simp [queueRows] at ok
    | succ fuel =>
      simp [queueRows,h,l,guard,← a] at ok
      subst rows
      simp
  | @fork node bits left right label aug bit tail value h l a child ih =>
    cases fuel with
    | zero => simp [queueRows] at ok
    | succ fuel =>
      have small : label.length < (label ++ bit::tail).length := by simp
      have size : (label ++ bit::tail).length - label.length - 1 = tail.length := by simp
      simp only [queueRows,h,l,ite_eq_right (Nat.ne_of_lt small),size,bind,pure,Option.bind_some] at ok
      simp [guard,a,Option.bind_eq_some_iff] at ok
      obtain ⟨x,hx,y,hy,rfl⟩ := ok
      cases bit
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨(tail,value),ih fuel x hx,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(tail,value),ih fuel y hy,rfl⟩)

theorem rowPath (fuel n node : Nat) (rows : List QueueRow) (key : Bits) (value : Payload)
    (ok : queueRows read fuel n node = some rows) (mem : (key,value) ∈ rows) :
    key.length = n ∧ QueuePath read node key value := by
  induction fuel generalizing n node rows key with
  | zero => simp [queueRows] at ok
  | succ fuel ih =>
    simp [queueRows,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨bits,refs,h,label,rest,l,r⟩ := ok
    split at r
    · rename_i size
      simp [guard,Option.bind_eq_some_iff] at r
      obtain ⟨enough,rfl⟩ := r
      simp at mem
      obtain ⟨rfl,rfl⟩ := mem
      subst n
      exact ⟨rfl,.leaf (aug := rest.take 64) h (by simpa using l) (by simp [enough])⟩
    · split at r <;> try contradiction
      simp [guard,Option.bind_eq_some_iff] at r
      obtain ⟨⟨small,width⟩,a,ha,b,hb,rfl⟩ := r
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨⟨k,v⟩,m,e⟩ := List.mem_map.mp left
        simp [prependEdge] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨hk,path⟩ := ih _ _ _ k ha m
        have size : (label ++ false::k).length = n := by simp; omega
        exact ⟨size,.fork h (by rw [size]; exact l) width path⟩
      · obtain ⟨⟨k,v⟩,m,e⟩ := List.mem_map.mp right
        simp [prependEdge] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨hk,path⟩ := ih _ _ _ k hb m
        have size : (label ++ true::k).length = n := by simp; omega
        exact ⟨size,.fork h (by rw [size]; exact l) width path⟩

def queueSnapshot (table : Read) (wrapper : Nat) : Option (List QueueRow) :=
  match table wrapper with
  | some (true::aug,[root]) => if aug.length = 64 then queueRows table 353 352 root else none
  | some (false::aug,[]) => if aug = List.replicate 64 false then some [] else none
  | _ => none

theorem snapshotMember (wrapper : Nat) (rows : List QueueRow) (key : Bits) (value : Payload)
    (ok : queueSnapshot read wrapper = some rows) :
    (key,value) ∈ rows ↔ queueMember read wrapper key value = true := by
  unfold queueSnapshot at ok
  split at ok <;> try contradiction
  · rename_i aug root h
    split at ok <;> try contradiction
    rename_i size
    rw [queueMemberExact read wrapper root aug key value h]
    constructor
    · intro mem
      obtain ⟨n,path⟩ := rowPath read _ _ _ _ _ _ ok mem
      exact ⟨n,size,path⟩
    · rintro ⟨n,_,path⟩
      rw [← n] at ok
      exact pathInRows read path _ _ ok
  · rename_i aug h
    split at ok <;> try contradiction
    cases ok
    simp [queueMember,h]

/-- Compare full snapshots. Repeating a deletion of a missing key is a no-op. -/
def queueDelete (before after : Read) (oldRoot newRoot : Nat) (key : Bits) : Option Bool := do
  let xs ← queueSnapshot before oldRoot
  let ys ← queueSnapshot after newRoot
  return key.length == 352 && ys == xs.filter (fun row => row.1 != key)

theorem deleteExact (before after : Read) (oldRoot newRoot : Nat) (key k : Bits)
    (value : Payload) (ok : queueDelete before after oldRoot newRoot key = some true) :
    queueMember after newRoot k value = true ↔
      queueMember before oldRoot k value = true ∧ k ≠ key := by
  simp [queueDelete,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,h,g,_⟩ := ok
  rw [← snapshotMember before _ _ _ _ h,← snapshotMember after _ _ _ _ g]
  simp
#print axioms pathInRows
/-- Require exactly the supplied binding and preserve every other row in order. -/
def queueWrite (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) : Option Bool := do
  let xs ← queueSnapshot before oldRoot
  let ys ← queueSnapshot after newRoot
  return key.length == 352 && ys.filter (fun row => row.1 == key) == [(key,value)] &&
    ys.filter (fun row => row.1 != key) == xs.filter (fun row => row.1 != key)

theorem writeExact (before after : Read) (oldRoot newRoot : Nat) (key k : Bits)
    (value v : Payload) (ok : queueWrite before after oldRoot newRoot key value = some true) :
    queueMember after newRoot k v = true ↔
      (k = key ∧ v = value) ∨ (k ≠ key ∧ queueMember before oldRoot k v = true) := by
  simp [queueWrite,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,h,ys,g,⟨_,target⟩,others⟩ := ok
  rw [← snapshotMember before _ _ _ _ h,← snapshotMember after _ _ _ _ g]
  by_cases e : k = key
  · subst k
    simpa using congrArg (fun rows => (key,v) ∈ rows) target |>.to_iff
  · simpa [e] using congrArg (fun rows => (k,v) ∈ rows) others |>.to_iff

#print axioms writeExact
/-- Check a successful Add, excluding both replacement and idempotent writes. -/
def queueAdd (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) : Option Bool := do
  let rows ← queueSnapshot before oldRoot
  let written ← queueWrite before after oldRoot newRoot key value
  return written && rows.all (fun row => row.1 != key)

/-- A successful lookup_delete must also return the previous binding. -/
def queueTake (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) : Option Bool := do
  let deleted ← queueDelete before after oldRoot newRoot key
  return deleted && queueMember before oldRoot key value

theorem addExact (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) (ok : queueAdd before after oldRoot newRoot key value = some true) :
    (∀ v, queueMember before oldRoot key v ≠ true) ∧
    ∀ k v, queueMember after newRoot k v = true ↔
      (k = key ∧ v = value) ∨ (k ≠ key ∧ queueMember before oldRoot k v = true) := by
  simp [queueAdd,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨rows,h,written,absent⟩ := ok
  refine ⟨?_,fun k v => writeExact before after oldRoot newRoot key k value v written⟩
  intro v present
  have mem := (snapshotMember before oldRoot rows key v h).mpr present
  exact absent key v.1 v.2 mem rfl

theorem takeExact (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) (ok : queueTake before after oldRoot newRoot key value = some true) :
    queueMember before oldRoot key value = true ∧
    ∀ k v, queueMember after newRoot k v = true ↔
      queueMember before oldRoot k v = true ∧ k ≠ key := by
  simp [queueTake,bind,pure,Option.bind_eq_some_iff] at ok
  exact ⟨ok.2,fun k v => deleteExact before after oldRoot newRoot key k v ok.1⟩

#print axioms addExact
#print axioms takeExact
theorem splitCount (rows : List QueueRow) (key : Bits) :
    rows.length = (rows.filter (fun r => r.1 == key)).length +
      (rows.filter (fun r => r.1 != key)).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 = key <;> simp [h] <;> omega

/-- An accepted insertion adds one leaf and admits removal of that binding. -/
theorem addCount (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) (xs ys : List QueueRow)
    (a : queueSnapshot before oldRoot = some xs) (b : queueSnapshot after newRoot = some ys)
    (ok : queueAdd before after oldRoot newRoot key value = some true) :
    ys.length = xs.length + 1 ∧ queueTake after before newRoot oldRoot key value = some true := by
  have member := (addExact before after oldRoot newRoot key value ok).2 key value
  simp [queueAdd,queueWrite,a,b,bind,pure] at ok
  obtain ⟨⟨⟨width,target⟩,others⟩,absent⟩ := ok
  have same : xs.filter (fun r => r.1 != key) = xs := by
    apply List.filter_eq_self.mpr
    simpa using absent
  rw [same] at others
  have eq := splitCount ys key
  rw [target,others] at eq
  constructor
  · simpa [Nat.add_comm] using eq
  · simp [queueTake,queueDelete,b,a,others,width,member,bind,pure]

#print axioms splitCount
#print axioms addCount
/-- Distinct branch bits separate keys even when both edges share a cell. -/
theorem rowsDistinct (fuel n node : Nat) (rows : List QueueRow)
    (ok : queueRows read fuel n node = some rows) :
    rows.Pairwise (fun x y => x.1 ≠ y.1) := by
  induction fuel generalizing n node rows with
  | zero => simp [queueRows] at ok
  | succ fuel ih =>
    simp [queueRows,bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨bits,refs,h,label,rest,l,r⟩ := ok
    split at r
    · simp [guard,Option.bind_eq_some_iff] at r
      obtain ⟨_,rfl⟩ := r
      simp
    · split at r <;> try contradiction
      simp [guard,Option.bind_eq_some_iff] at r
      obtain ⟨_,a,ha,b,hb,rfl⟩ := r
      rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
      refine ⟨by simpa [prependEdge] using ih _ _ _ ha,
        by simpa [prependEdge] using ih _ _ _ hb,?_⟩
      intro x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      simp [prependEdge]

theorem uniqueBinding (rows : List QueueRow) (key : Bits) (value : Payload)
    (unique : rows.Pairwise (fun x y => x.1 ≠ y.1)) (mem : (key,value) ∈ rows) :
    rows.filter (fun r => r.1 == key) = [(key,value)] := by
  induction rows with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp mem with e | m
    · subst r
      have empty : rs.filter (fun x => x.1 == key) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simpa using Ne.symm (first x hx)
      simp [empty]
    · have ne : r.1 ≠ key := first _ m
      simp [ne,ih tail m]

theorem takeCount (before after : Read) (oldRoot newRoot : Nat) (key : Bits)
    (value : Payload) (xs ys : List QueueRow)
    (a : queueSnapshot before oldRoot = some xs) (b : queueSnapshot after newRoot = some ys)
    (ok : queueTake before after oldRoot newRoot key value = some true) :
    xs.length = ys.length + 1 := by
  have mem := (snapshotMember before _ _ _ _ a).mpr
    (takeExact before after oldRoot newRoot key value ok).1
  have distinct : xs.Pairwise (fun x y => x.1 ≠ y.1) := by
    unfold queueSnapshot at a
    split at a <;> try contradiction
    · split at a <;> try contradiction
      exact rowsDistinct before _ _ _ _ a
    · split at a <;> try contradiction
      cases a
      simp
  simp [queueTake,queueDelete,a,b,bind,pure] at ok
  rw [splitCount xs key,uniqueBinding xs key value distinct mem,← ok.1.2]
  simp [Nat.add_comm]

#print axioms rowsDistinct
#print axioms uniqueBinding
#print axioms takeCount
structure QueueStep where
  adding : Bool
  key : Bits
  value : Payload
  table : Read
  root : Nat

/-- Each step starts from the preceding result. Return the final leaf count. -/
def queueTrace (table : Read) (root : Nat) : List QueueStep → Option Nat
  | [] => (queueSnapshot table root).map List.length
  | s::ss => do
    let ok ← (if s.adding then queueAdd else queueTake) table s.table root s.root s.key s.value
    guard ok
    queueTrace s.table s.root ss

theorem traceCount (table : Read) (root : Nat) (steps : List QueueStep)
    (xs : List QueueRow) (final : Nat) (a : queueSnapshot table root = some xs)
    (ok : queueTrace table root steps = some final) :
    xs.length + (steps.filter (·.adding)).length =
      final + (steps.filter (fun s => !s.adding)).length := by
  induction steps generalizing table root xs with
  | nil => simp [queueTrace,a] at ok; simp [ok]
  | cons s ss ih =>
    cases b : s.adding
    · simp [queueTrace,b,bind,Option.bind_eq_some_iff,guard] at ok
      obtain ⟨op,rest⟩ := ok
      cases h : queueSnapshot s.table s.root with
      | none => simp [queueTake,queueDelete,h,bind,a] at op
      | some ys =>
        have delta := takeCount table s.table root s.root s.key s.value xs ys a h op
        have tail := ih _ _ _ h rest
        simp [b]
        omega
    · simp [queueTrace,b,bind,Option.bind_eq_some_iff,guard] at ok
      obtain ⟨op,rest⟩ := ok
      cases h : queueSnapshot s.table s.root with
      | none => simp [queueAdd,queueWrite,h,bind,a] at op
      | some ys =>
        have delta := (addCount table s.table root s.root s.key s.value xs ys a h op).1
        have tail := ih _ _ _ h rest
        simp [b]
        omega

#print axioms traceCount
/-- Read the endpoint without consulting intermediate operations. -/
def endMember (table : Read) (root : Nat) (key : Bits) (v : Payload) : List QueueStep → Bool
  | [] => queueMember table root key v
  | s::ss => endMember s.table s.root key v ss

/-- Replay a single binding from operation fields alone, ignoring output cells. -/
def replayMember (key : Bits) (v : Payload) (initial : Bool) (steps : List QueueStep) : Bool :=
  steps.foldl (fun prior s => if key == s.key then s.adding && v == s.value else prior) initial

theorem traceMember (table : Read) (root : Nat) (steps : List QueueStep)
    (final : Nat) (key : Bits) (v : Payload) (ok : queueTrace table root steps = some final) :
    endMember table root key v steps =
      replayMember key v (queueMember table root key v) steps := by
  induction steps generalizing table root with
  | nil => rfl
  | cons s ss ih =>
    have next : queueMember s.table s.root key v =
        (if key == s.key then s.adding && v == s.value else queueMember table root key v) ∧
        queueTrace s.table s.root ss = some final := by
      cases b : s.adding
      · simp [queueTrace,b,bind,Option.bind_eq_some_iff,guard] at ok
        refine ⟨?_,ok.2⟩
        have h := (takeExact table s.table root s.root s.key s.value ok.1).2 key v
        apply Bool.eq_iff_iff.mpr
        rw [h]
        by_cases e : key = s.key <;> simp [e]
      · simp [queueTrace,b,bind,Option.bind_eq_some_iff,guard] at ok
        refine ⟨?_,ok.2⟩
        have h := (addExact table s.table root s.root s.key s.value ok.1).2 key v
        apply Bool.eq_iff_iff.mpr
        rw [h]
        by_cases e : key = s.key <;> simp [e]
    rw [endMember,ih _ _ next.2,next.1]
    rfl

#print axioms traceMember
#print axioms rowPath
#print axioms snapshotMember
#print axioms deleteExact
#print axioms pathTime
#print axioms timePath
#print axioms earliestMember
#print axioms memberBound
#print axioms emptySummary
#print axioms combineMin
#print axioms queueTimesMin
#print axioms wrapperMinimum
#print axioms minimumWitness
#print axioms queuePathComplete
#print axioms queuePathSound
#print axioms queueMemberExact
#print axioms queuePathUnique
#print axioms regularRound
#print axioms enqueuedExact
#print axioms queueBatchExact
#print axioms enqueuedUnique
#print axioms messageKeysExact
#print axioms pendingExact
#print axioms pendingFunds
#print axioms pendingBound
#print axioms rentChainFlow
#print axioms rentChainSettlement
#print axioms bounceTotalsAppend
#print axioms rentChainSound
#print axioms rentChainTime
#print axioms rentChainUnique
#print axioms stableStorageIff
#print axioms meteredStorageIff
#print axioms wrappedStorageIff
#print axioms ordinaryReuse
#print axioms ordinaryBelow
#print axioms ordinaryGraph
#print axioms matchesAbove
#print axioms matchesBelow
#print axioms matchesPresence
#print axioms verifyAbove
#print axioms ordinaryOutput
#print axioms paddedSize
#print axioms forkSize
#print axioms cellsEncode
#print axioms rootDepth
#print axioms nodeFits
#print axioms wireSplit
#print axioms wireBranch
#print axioms orderedSplit
#print axioms buildImage
#print axioms checkedTotal
#print axioms ordinaryTotal
#print axioms xorZero
#print axioms lastBound
#print axioms branchHigh
#print axioms splitHigh
#print axioms buildTotal
#print axioms build256
#print axioms entriesIff
#print axioms boundLookup
#print axioms checkedLookup
#print axioms graphLookup
#print axioms stripIff
#print axioms parseEncoded
#print axioms lookupIff
#print axioms lookupMissing
#print axioms lookupUnique
#print axioms unaryRound
#print axioms labelWord
#print axioms readEncoded
#print axioms encodedUnique
#print axioms labelCost
#print axioms leavesExact
#print axioms nodeCount
#print axioms edgeSupport
#print axioms rowBounds
#print axioms rowsExact
#print axioms reusedDictionary
#print axioms rebuiltDictionary
#print axioms outputExact
#print axioms fullIff
#print axioms updateExact
#print axioms detailsLayout
#print axioms adjustExact
#print axioms adjustedUsage
#print axioms changedRefs
#print axioms meteredIff
#print axioms recountExact
#print axioms activeUsage
#print axioms splitAccrued
#print axioms ceiling
#print axioms noElapsed
#print axioms pricedFields
#print axioms pricedDebit
#print axioms accepted
#print axioms conserved
#print axioms missing
#print axioms absentIff
end Machine.BounceAccount
