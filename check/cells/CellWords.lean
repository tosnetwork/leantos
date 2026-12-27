import Cells

-- Numeric selectors used by the replay reader.
namespace CellSelectors
def cell_flags (n : Nat) (special : Bool) : Nat := (if special then (n + 8) else n)
def cell_indexOk (start : Nat) («end» : Nat) (offset : Nat) : Nat := (if ((start + offset) = «end») then 1 else 0)
def cell_cached («end» : Nat) (uses : Nat) : Nat := ((«end» + «end») + (if (1 < uses) then 1 else 0))
def cell_cacheMatches («end» : Nat) (uses : Nat) (stored : Nat) : Nat := (if ((cell_cached «end» uses) = stored) then 1 else 0)
def cell_rootCount (legacy : Bool) (count : Nat) : Nat := (if legacy then (if (count = 1) then 1 else 0) else (if (count = 0) then 0 else 1))
def cell_shape (tag : Nat) (bits : Nat) (refs : Nat) : Nat :=
  (if (tag = 2) then (if (bits = 264) then (if (refs = 0) then 1 else 0) else 0) else
  (if (tag = 3) then (if (bits = 280) then (if (refs = 1) then 1 else 0) else 0) else
  (if (tag = 4) then (if (bits = 552) then (if (refs = 2) then 1 else 0) else 0) else 0)))
def cell_rootTag (tag : Nat) : Nat := (tag + 16)
def cell_depthStep (parent : Nat) (prior : Nat) : Nat := (if (parent < 1024) then (if (parent < prior) then prior else (parent + 1)) else 0)
def cell_payloadBits (d : Nat) (last : Nat) : Nat :=
  (if ((d % 2) = 0) then ((d / 2) * 8) else
  (if ((last % 2) = 0) then (if ((last % 4) = 0) then (if ((last % 8) = 0) then (if ((last % 16) = 0) then (if ((last % 32) = 0) then (if ((last % 64) = 0) then (if ((last % 128) = 0) then 1024 else (((d / 2) * 8) + 1)) else (((d / 2) * 8) + 2)) else (((d / 2) * 8) + 3)) else (((d / 2) * 8) + 4)) else (((d / 2) * 8) + 5)) else (((d / 2) * 8) + 6)) else (((d / 2) * 8) + 7)))
def cell_lengthByte (bits : Nat) : Nat := ((bits / 8) + ((bits + 7) / 8))
def cell_metadataSlot (index : Nat) : Nat := (34 * index)
end CellSelectors
namespace CellFields
open CellSelectors Cells
def domain (m bits : Nat) : Prop := m ≤ 4 ∧ bits ≤ 1023
def desc (m : Nat) (special : Bool) (bits : Nat) :=
  let tag := if special then m + 8 else m
  let size := 2 * (bits / 8)
  let odd := if bits % 8 = 0 then 0 else 1
  (tag, (size + odd) % 256)
def edge (i n j : Nat) := if j ≤ i ∨ j ≥ n then 0 else 1
def enough (a k n : Nat) := if a > n then 0 else if k ≤ n - a then 1 else 0
def payload (d last : Nat) :=
  let base := d / 2 * 8
  if d % 2 = 0 then base else
  if last % 2 ≠ 0 then base + 7 else
  if last % 4 ≠ 0 then base + 6 else
  if last % 8 ≠ 0 then base + 5 else
  if last % 16 ≠ 0 then base + 4 else
  if last % 32 ≠ 0 then base + 3 else
  if last % 64 ≠ 0 then base + 2 else
  if last % 128 ≠ 0 then base + 1 else 1024
def badBits (bits : Nat) : Prop := bits > 1023
def emitTag (a bits : Nat) := desc ((a%8)%256) (decide (a ≥ 8)) (bits%65536)
def fetch : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0,bs)
  | w+1, bs => do
    let (hi,b::rest) ← fetch w bs | none
    if hi < 72057594037927936 then pure (hi*256+b%256,rest) else none

theorem fit (m b : Nat) (s : Bool) (ok : domain m b) :
    m + 8 < 256 ∧ b < 65536 ∧ b + 7 < 65536 ∧
    2*(b/8) + (if b%8=0 then 0 else 1) < 256 ∧
    (desc m s b).1 < 16 ∧ (desc m s b).2 < 256 := by
  unfold domain at ok
  simp only [desc]
  repeat' first | omega | split

theorem exactDesc (m b : Nat) (s : Bool) (ok : domain m b) :
    desc m s b = (cell_flags m s,cell_lengthByte b) := by
  unfold domain at ok
  simp only [desc, cell_flags, cell_lengthByte, Prod.mk.injEq,true_and]
  repeat' first | omega | split

theorem payloadExact (d x : Nat) : payload d x = cell_payloadBits d x := by
  simp only [payload,cell_payloadBits,ne_eq,ite_not]

theorem payloadRange (d x : Nat) (byte : d < 256) :
    payload d x ≤ 1024 ∧ (badBits (payload d x) ↔ d%2=1 ∧ x%128=0) ∧
    (¬badBits (payload d x) → cell_lengthByte (payload d x) = d) := by
  unfold badBits payload cell_lengthByte
  dsimp
  repeat' first | omega | split

theorem callerDesc (a d x : Nat) (tag : a < 16) (byte : d < 256)
    (refs : a%8 ≤ 4) (ok : ¬badBits (payload d x)) :
    domain (a%8) (payload d x) ∧ emitTag a (payload d x) = (a,d) := by
  have h : domain (a%8) (payload d x) := ⟨refs, Nat.le_of_not_gt ok⟩
  refine ⟨h,?_⟩
  rw [emitTag,Nat.mod_eq_of_lt (show a%8 < 256 by omega),
      Nat.mod_eq_of_lt (fit _ _ false h).2.1, exactDesc _ _ _ h,(payloadRange d x byte).2.2 ok]
  simp only [cell_flags,decide_eq_true_eq,Prod.mk.injEq,and_true]
  split <;> omega

theorem accum (w : Nat) (xs : List Nat) (v : Nat) (tail : List Nat)
    (ok : Wide.consume w xs = some (v,tail)) (byte : ∀ b ∈ xs, b < 256) :
    v < 256^w ∧ ∀ b ∈ tail, b < 256 := by
  induction w generalizing v tail with
  | zero => simp [Wide.consume] at ok; obtain ⟨rfl,rfl⟩ := ok; exact ⟨by decide,byte⟩
  | succ w ih =>
    cases e : Wide.consume w xs with
    | none => simp [Wide.consume,e] at ok
    | some p =>
      rcases p with ⟨hi,_|⟨b,rest⟩⟩
      · simp [Wide.consume,e] at ok
      obtain ⟨bound,range⟩ := ih _ _ e
      simp [Wide.consume,e] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have h := range b (by simp)
      rw [Nat.pow_succ]
      exact ⟨by omega,fun i hi => range i (by simp [hi])⟩

theorem wordAll (w : Nat) (bs : List Nat) (room : w ≤ bs.length) :
    ∃ v, Wide.consume w bs = some (v,bs.drop w) := by
  induction w with
  | zero => exact ⟨0,rfl⟩
  | succ w ih =>
    obtain ⟨v,h⟩ := ih (by omega)
    have next : bs.drop w = bs[w] :: bs.drop (w+1) := List.drop_eq_getElem_cons (by omega)
    rw [next] at h
    exact ⟨v*256+bs[w],by rw [Wide.consume,h];rfl⟩
end CellFields

-- The driver uses an absolute offset, while Wide.consume takes the remaining bytes.
namespace CellWords
open CellFields Cells Cells.Wide
def wordLoop (bytes : List Nat) (pos : Nat) : Nat → Option Nat
  | 0 => some 0
  | i+1 => do
    let x ← wordLoop bytes pos i
    if x < 72057594037927936 then
      let b ← bytes[pos+i]?
      some (x*256+b%256)
    else none

def emitLoop (out : List Nat) (x w : Nat) : Nat → List Nat
  | 0 => out
  | i+1 => emitLoop out x w i ++ [((x >>> ((w-i-1)*8)) % 256)%2^32]
theorem wordStep (bytes : List Nat) (pos w : Nat) :
    fetch w (bytes.drop pos) =
      (wordLoop bytes pos w).map fun x => (x,bytes.drop (pos+w)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [fetch,ih]
    cases e : wordLoop bytes pos w with
    | none => simp [wordLoop,e]
    | some x =>
      rw [wordLoop,e]
      by_cases test : pos+w < bytes.length
      · rw [List.drop_eq_getElem_cons test]
        simp [List.getElem?_eq_getElem test,Nat.add_assoc]
      · rw [List.drop_eq_nil_of_le (by omega : bytes.length ≤ pos+w)]
        simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt test)]

theorem fetchWide (w : Nat) (xs : List Nat) (width : w ≤ 8)
    (byte : ∀ b ∈ xs, b < 256) : fetch w xs = consume w xs := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [fetch,ih (by omega),consume]
    cases e : consume w xs with
    | none => rfl
    | some p =>
      rcases p with ⟨hi,_|⟨b,rest⟩⟩
      · rfl
      have hh := accum w xs hi (b::rest) e byte
      have safe : hi < 72057594037927936 :=
        Nat.lt_of_lt_of_le hh.1 (Nat.pow_le_pow_right (by decide) (show w ≤ 7 by omega))
      have hh' := hh.2 b (by simp)
      simp [safe,Nat.mod_eq_of_lt hh']

theorem readAt (bs : List Nat) (a w : Nat) (width : w ≤ 8)
    (byte : ∀ b ∈ bs, b < 256) :
    consume w (bs.drop a) =
      (wordLoop bs a w).map fun x => (x,bs.drop (a+w)) := by
  rw [←fetchWide w _ width (fun b h => byte b (List.mem_of_mem_drop h)),wordStep]

theorem wordRoom (w : Nat) (xs : List Nat) :
    consume w xs = none ↔ xs.length < w := by
  induction w with
  | zero => simp [consume]
  | succ w ih =>
    by_cases h : w ≤ xs.length
    · obtain ⟨v,eq⟩ := wordAll _ _ h
      by_cases t : w < xs.length
      · rw [List.drop_eq_getElem_cons t] at eq
        rw [consume,eq]
        simp only [Option.bind_eq_bind,Option.bind_some]
        simp; exact t
      · rw [List.drop_eq_nil_of_le (by omega)] at eq
        simp [consume,eq,show xs.length < w+1 by omega]
    · rw [consume,ih.mpr (by omega)]
      simp [show xs.length < w+1 by omega]

theorem refused (bs : List Nat) (a w : Nat) (width : w ≤ 8)
    (byte : ∀ b ∈ bs, b < 256) :
    wordLoop bs a w = none ↔ (bs.drop a).length < w := by
  rw [←wordRoom,readAt _ _ _ width byte]
  simp

theorem limits (x b i w : Nat) (width : w ≤ 8) (k : i < w)
    (acc : x < 256^i) (byte : b < 256) :
    i+1 ≤ w ∧ w-i-1 < 8 ∧ (w-i-1)*8 < 64 ∧ x < 72057594037927936 ∧
    x*256+b < 2^64 := by
  have safe : x < 256^7 :=
    Nat.lt_of_lt_of_le acc (Nat.pow_le_pow_right (by decide) (by omega))
  omega

theorem emitPart (out : List Nat) (x w k : Nat) (bound : k ≤ w) :
    emitLoop out x w k = out ++ emit k (x >>> ((w-k)*8)) := by
  induction k with
  | zero => simp [emitLoop,emit]
  | succ k ih =>
    have rel : (w-k)*8 = (w-(k+1))*8 + 8 := by omega
    rw [emitLoop,ih (by omega),emit,rel,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 8, List.append_assoc]
    rw [show w-k-1 = w-(k+1) by omega, Nat.mod_eq_of_lt
      (show (x >>> ((w-(k+1))*8))%256 < 2^32 by omega)]

theorem emitExact (out : List Nat) (x w : Nat) :
    emitLoop out x w w = out ++ emit w x := by
  simp [emitPart out x w w (Nat.le_refl w)]

theorem low (x w : Nat) : emit w (x % (256^w)) = emit w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [emit,emit,Nat.pow_succ',Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod,ih]

theorem readBack (out tail : List Nat) (x w : Nat) (width : w ≤ 8)
    (pre : ∀ b ∈ out, b < 256) (post : ∀ b ∈ tail, b < 256) :
    wordLoop (emitLoop out x w w ++ tail) out.length w = some (x % 256^w) := by
  rw [emitExact,List.append_assoc]
  have bytes' : ∀ b ∈ out ++ (emit w x ++ tail), b < 256 := by
    intro b hb
    simp at hb
    exact hb.elim (pre b) (fun h => h.elim (bytes w x b) (post b))
  have e := readAt _ out.length w width bytes'
  rw [List.drop_left,← low x w,word w _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) tail] at e
  cases h : wordLoop (out ++ (emit w x ++ tail)) out.length w with
  | none => rw [low,h] at e; contradiction
  | some v => rw [low,h] at e; simp at e; rw [e.1]

theorem emitRead (w : Nat) (bs : List Nat) (x : Nat)
    (byte : ∀ b ∈ bs, b < 256) (ok : consume w bs = some (x,bs.drop w)) :
    emit w x = bs.take w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    have room : w < bs.length := by
      apply Classical.byContradiction;intro bad
      rw [(wordRoom _ _).mpr (by omega)] at ok
      contradiction
    obtain ⟨v,h⟩ := wordAll w bs (by omega)
    have hx := ih _ h
    have small := byte bs[w] (by simp)
    rw [List.drop_eq_getElem_cons room] at h
    rw [consume,h] at ok
    have eq : v*256+bs[w]=x := congrArg Prod.fst (Option.some.inj ok)
    rw [emit,List.take_add_one,List.getElem?_eq_getElem room,show x/256=v by omega,
        show x%256=bs[w] by omega,hx]
    rfl

theorem copyRange (bs out : List Nat) (a w : Nat) (width : w ≤ 8)
    (byte : ∀ b ∈ bs, b < 256) (room : w ≤ (bs.drop a).length) :
    ∃ x, wordLoop bs a w = some x ∧ x < 256^w ∧ x < 2^64 ∧
      emitLoop out x w w = out ++ (bs.drop a).take w := by
  obtain ⟨x,h⟩ := wordAll w _ room
  have range : ∀ b ∈ bs.drop a, b < 256 := fun b hb => byte b (List.mem_of_mem_drop hb)
  have fit := (accum _ _ _ _ h range).1
  refine ⟨x,?_,fit,Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) width),?_⟩
  · rw [readAt _ _ _ width byte] at h
    cases e : wordLoop bs a w with
    | none => rw [e] at h; contradiction
    | some v => rw [e] at h; simp at h; rw [h]
  · rw [emitExact,emitRead _ _ _ range h]
end CellWords

-- Compare the four little-endian trailer bytes with Cells.Frame.checksum.
namespace CellTrailer
def tick (v : UInt32) :=
  let low := v &&& 1
  let q := v >>> 1
  if low != 0 then q ^^^ 0x82f63b78 else q

def rounds : Nat → UInt32 → UInt32
  | 0,v => v
  | n+1,v => rounds n (tick v)

def feed (v : UInt32) (byte : Nat) := rounds 8 (v ^^^ byte.toUInt32)

def walk (v : UInt32) : List Nat → UInt32
  | [] => v
  | b::bs => walk (feed v b) bs

def finish (bs : List Nat) := ~~~(walk 0xffffffff bs)
def byteAt (v : UInt32) (j : Nat) :=
  ((v >>> (8*j).toUInt32) &&& 255).toNat
def trailer (bs : List Nat) := (List.range 4).map (byteAt (finish bs))
end CellTrailer
namespace CellTrailer
open Cells Frame
theorem bit (v : UInt32) : tick v =
    (if v &&& 1 == 0 then v >>> 1 else (v >>> 1) ^^^ 0x82f63b78) := by
  simp [tick,bne]

theorem byte (v : UInt32) (x : Nat) : feed v x = crcByte v x := by
  simp only [crcByte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [feed,rounds,bit]
  rfl

theorem loop (xs : List Nat) (v : UInt32) : walk v xs = xs.foldl crcByte v := by
  induction xs generalizing v with
  | nil => rfl
  | cons b bs ih => simp only [walk,ih,byte,List.foldl_cons]

theorem flip (v : UInt32) : ~~~v = v ^^^ 0xffffffff := (UInt32.xor_neg_one (a := v)).symm

theorem word (xs : List Nat) : finish xs = xs.foldl crcByte 0xffffffff ^^^ 0xffffffff := by
  rw [finish,loop,flip]

theorem octet (v : UInt32) (j : Nat) (h : j<4) :
    byteAt v j = v.toNat / (2^(8*j)) % 256 := by
  have hm : (8*j).toUInt32.toNat % 32 = 8*j := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    omega
  rw [byteAt,UInt32.toNat_and,UInt32.toNat_shiftRight,hm,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem little (v : UInt32) :
    (List.range 4).map (byteAt v) = (Wide.emit 4 v.toNat).reverse := by
  rw [show List.range 4 = [0,1,2,3] by decide]
  simp only [List.map_cons,List.map_nil,octet v 0 (by decide),octet v 1 (by decide),
    octet v 2 (by decide),octet v 3 (by decide)]
  simp [Wide.emit,Nat.div_div_eq_div_mul]

theorem exactTrailer (xs : List Nat) : trailer xs = Frame.checksum xs := by
  rw [trailer,little,word]
  rfl
end CellTrailer

#print axioms CellFields.fit
#print axioms CellFields.exactDesc
#print axioms CellFields.payloadExact
#print axioms CellFields.payloadRange
#print axioms CellFields.callerDesc
#print axioms CellFields.accum
#print axioms CellFields.wordAll
#print axioms CellWords.wordStep
#print axioms CellWords.fetchWide
#print axioms CellWords.readAt
#print axioms CellWords.wordRoom
#print axioms CellWords.refused
#print axioms CellWords.limits
#print axioms CellWords.emitPart
#print axioms CellWords.emitExact
#print axioms CellWords.low
#print axioms CellWords.readBack
#print axioms CellWords.emitRead
#print axioms CellWords.copyRange
#print axioms CellTrailer.bit
#print axioms CellTrailer.byte
#print axioms CellTrailer.loop
#print axioms CellTrailer.flip
#print axioms CellTrailer.word
#print axioms CellTrailer.octet
#print axioms CellTrailer.little
#print axioms CellTrailer.exactTrailer
