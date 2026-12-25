namespace Cells

-- Single root, no index, one-byte sizes. Payload includes its completion
-- bit if the bit length is not divisible by eight. Indices preserve sharing.
structure Record where
  special : Bool
  odd : Bool
  payload : List Nat
  refs : List Nat
  deriving DecidableEq, Repr

def Record.wire (c : Record) : List Nat :=
  (c.special.toNat*8 + c.refs.length) :: (2*c.payload.length - c.odd.toNat) ::
    (c.payload ++ c.refs)

def Record.valid (c : Record) : Prop :=
  c.refs.length ≤ 4 ∧ (c.odd = true → 0 < c.payload.length) ∧
  2*c.payload.length - c.odd.toNat ≤ 255 ∧ (∀ b ∈ c.payload, b < 256)

def read : List Nat → Option (Record × List Nat)
  | a::b::tail => do
    let n := (b+1)/2
    let m := a%8
    if a ≥ 16 ∨ m > 4 ∨ b > 255 ∨ tail.length < n+m then none else
      some (⟨decide (8 ≤ a),decide (b%2=1),tail.take n,(tail.drop n).take m⟩,tail.drop (n+m))
  | _ => none

theorem record (c : Record) (rest : List Nat) (ok : c.valid) :
    read (c.wire ++ rest) = some (c,rest) := by
  rcases c with ⟨s,o,p,r⟩
  cases s <;> cases o <;> simp [Record.valid] at ok <;>
    simp [read,Record.wire] <;>
    simp [show r.length%8=r.length by omega,
      show (2*p.length+1)/2=p.length by omega] <;>
    try omega
  all_goals simp [show (2*p.length-1+1)/2=p.length by omega] <;> omega

def encode (cs : List Record) := cs.flatMap Record.wire

def scan : Nat → List Nat → Option (List Record × List Nat)
  | 0,bs => some ([],bs)
  | n+1,bs => do
    let (c,tail) ← read bs
    let (cs,rest) ← scan n tail
    pure (c::cs,rest)

theorem records (cs : List Record) (ok : ∀ c ∈ cs, c.valid) (tail : List Nat) :
    scan cs.length (encode cs ++ tail) = some (cs,tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons,encode,List.flatMap_cons,List.append_assoc,scan]
    rw [record c _ (ok c (by simp))]
    have h := ih (fun d hd => ok d (by simp [hd]))
    simp [encode] at h
    simp [h]

def pack (cs : List Record) :=
  [181,238,156,114,1,1,cs.length,1,0,(encode cs).length,0] ++ encode cs

def unpack : List Nat → Option (List Record)
  | 181::238::156::114::1::1::n::1::0::size::0::bytes => do
    if bytes.length ≠ size then none else
      let (cs,rest) ← scan n bytes
      if rest.isEmpty then some cs else none
  | _ => none

theorem roundtrip (cs : List Record) (ok : ∀ c ∈ cs, c.valid) :
    unpack (pack cs) = some cs := by
  have h := records cs ok []
  simp only [List.append_nil] at h
  simp [unpack,pack,h]

theorem semantic (cs : List Record) (ok : ∀ c ∈ cs, c.valid)
    (observe : List Record → Nat) :
    (unpack (pack cs)).map observe = some (observe cs) := by
  rw [roundtrip cs ok]
  rfl

theorem unique (xs ys : List Record) (a : ∀ c ∈ xs, c.valid) (b : ∀ c ∈ ys, c.valid)
    (same : pack xs = pack ys) : xs = ys := by
  have h := roundtrip xs a
  rw [same,roundtrip ys b] at h
  exact (Option.some.inj h).symm

theorem truncated (n size : Nat) (bytes : List Nat) (h : bytes.length < size) :
    unpack ([181,238,156,114,1,1,n,1,0,size,0] ++ bytes) = none := by
  simp [unpack,show bytes.length ≠ size by omega]

def forward (i n j : Nat) := decide (i < j ∧ j < n)

theorem decreases (i n j : Nat) (h : forward i n j) : n-j < n-i := by
  simp [forward] at h
  omega

def shared : List Record := [⟨false,false,[],[1,1]⟩,⟨false,false,[42],[]⟩]

theorem witness : unpack (pack shared) = some shared ∧ pack shared =
    [181,238,156,114,1,1,2,1,0,7,0,2,0,1,1,0,2,42] := by decide

end Cells
#print axioms Cells.record
#print axioms Cells.records
#print axioms Cells.roundtrip
#print axioms Cells.semantic
#print axioms Cells.unique
#print axioms Cells.truncated
#print axioms Cells.decreases
#print axioms Cells.witness

namespace Cells

def Profile (cs : List Record) : Prop :=
  0 < cs.length ∧ cs.length ≤ 255 ∧ (encode cs).length ≤ 255 ∧
  (∀ c ∈ cs, c.valid) ∧
  (∀ i c, cs[i]? = some c → ∀ j ∈ c.refs, i < j ∧ j < cs.length)

theorem byteRange (cs : List Record) (ok : Profile cs) :
    ∀ b ∈ pack cs, b ≤ 255 := by
  obtain ⟨_,len,size,valid,refs⟩ := ok
  have enc : ∀ b ∈ encode cs, b ≤ 255 := by
    intro b hb
    obtain ⟨c,hc,hin⟩ := List.mem_flatMap.mp hb
    obtain ⟨n,_,k,p⟩ := valid c hc
    simp only [Record.wire,List.mem_cons,List.mem_append] at hin
    rcases hin with h|h|h|h
    · cases he : c.special <;> simp [he] at h <;> omega
    · omega
    · exact Nat.le_of_lt_succ (p b h)
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
      have := refs i c hi b h
      omega
  intro b hb
  simp [pack] at hb
  specialize enc b
  rcases hb with h|h|h|h|h|h|h|h|h|h|h <;> first | omega | exact enc h

theorem byteRoundtrip (cs : List Record) (ok : Profile cs) :
    let bytes := (pack cs).map UInt8.ofNat
    unpack (bytes.map UInt8.toNat) = some cs := by
  have h : ((pack cs).map UInt8.ofNat).map UInt8.toNat = pack cs := by
    rw [List.map_map]
    refine Eq.trans (b := (pack cs).map id) ?_ ?_
    · apply List.map_congr_left
      intro b hb
      have := byteRange cs ok b hb
      simp [Nat.mod_eq_of_lt (show b < 256 by omega)]
    · simp
  dsimp
  rw [h]
  exact roundtrip cs ok.2.2.2.1

end Cells
#print axioms Cells.byteRange
#print axioms Cells.byteRoundtrip

namespace Cells.Wide

-- Big-endian width, followed by an arbitrary suffix.
def emit : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, x => emit w (x/256) ++ [x%256]

def consume : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0,bs)
  | w+1, bs => do
    let (hi,b::rest) ← consume w bs | none
    pure (hi*256+b,rest)

theorem word (w x : Nat) (fit : x < 256^w) (tail : List Nat) :
    consume w (emit w x ++ tail) = some (x,tail) := by
  induction w generalizing x tail with
  | zero => simp at fit; simp [consume,emit,show x = 0 by omega]
  | succ w ih =>
    have h : x/256 < 256^w := by rw [Nat.pow_succ] at fit; omega
    simp [emit,consume,List.append_assoc,ih _ h]
    omega

theorem bytes (w x : Nat) : ∀ b ∈ emit w x, b < 256 := by
  induction w generalizing x with
  | zero => simp [emit]
  | succ w ih =>
    intro b hb
    simp [emit] at hb
    rcases hb with h|rfl
    · exact ih _ b h
    · omega

def many (w : Nat) := List.flatMap (emit w)

def takeMany (w : Nat) : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (x,rest) ← consume w bs
    let (xs,tail) ← takeMany w n rest
    pure (x::xs,tail)

theorem sequence (w : Nat) (xs tail : List Nat) (fit : ∀ x ∈ xs, x < 256^w) :
    takeMany w xs.length (many w xs ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at fit
    simp only [many,List.length_cons,List.flatMap_cons,List.append_assoc,takeMany]
    rw [word w x fit.1]
    simp [many] at ih
    simp [ih fit.2]

def wire (w : Nat) (c : Record) :=
  (c.special.toNat*8+c.refs.length) :: (2*c.payload.length-c.odd.toNat) ::
    (c.payload ++ many w c.refs)

def read (w : Nat) : List Nat → Option (Record × List Nat)
  | a::b::tail => do
    let n := (b+1)/2
    let m := a%8
    if a ≥ 16 ∨ m > 4 ∨ b > 255 ∨ tail.length < n then none else
      let (refs,rest) ← takeMany w m (tail.drop n)
      pure (⟨decide (8 ≤ a),decide (b%2=1),tail.take n,refs⟩,rest)
  | _ => none

def valid (w : Nat) (c : Record) := c.valid ∧ ∀ x ∈ c.refs, x < 256^w

theorem record (w : Nat) (c : Record) (tail : List Nat) (ok : valid w c) :
    read w (wire w c ++ tail) = some (c,tail) := by
  rcases c with ⟨s,o,p,r⟩
  obtain ⟨⟨hr,hp,hb,_⟩,hf⟩ := ok
  simp only at hr hp hb hf
  have len : (2*p.length-o.toNat+1)/2 = p.length := by
    cases o <;> simp_all <;> omega
  have mod : (s.toNat*8+r.length)%8 = r.length := by
    cases s <;> simp <;> omega
  have odd : decide ((2*p.length-o.toNat)%2=1) = o := by
    cases o <;> simp_all <;> omega
  have tag : decide (8 ≤ s.toNat*8+r.length) = s := by
    cases s <;> simp <;> omega
  have small : s.toNat*8+r.length < 16 := by cases s <;> simp <;> omega
  simp [read,wire,len,mod,odd,tag,Nat.not_le.mpr small,Nat.not_lt.mpr hr,
    Nat.not_lt.mpr hb,sequence w r tail hf]

def scan (w : Nat) : Nat → List Nat → Option (List Record × List Nat)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (c,rest) ← read w bs
    let (cs,tail) ← scan w n rest
    pure (c::cs,tail)

theorem records (w : Nat) (cs : List Record) (tail : List Nat) (ok : ∀ c ∈ cs, valid w c) :
    scan w cs.length (cs.flatMap (wire w) ++ tail) = some (cs,tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp at ok
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,scan]
    rw [record w c _ ok.1]
    simp [ih ok.2]

def pack (w z : Nat) (roots : List Nat) (cs : List Record) :=
  let body := cs.flatMap (wire w)
  [181,238,156,114,w,z] ++ (emit w cs.length ++ (emit w roots.length ++
    (emit w 0 ++ (emit z body.length ++ (many w roots ++ body)))))

def unpack : List Nat → Option (List Nat × List Record)
  | 181::238::156::114::w::z::bs => do
    if w = 0 ∨ w > 4 ∨ z = 0 ∨ z > 8 then none else
      let (n,b) ← consume w bs
      let (r,b) ← consume w b
      let (a,b) ← consume w b
      let (size,b) ← consume z b
      if a ≠ 0 ∨ r > b.length ∨ n > size/2 then none else
        let (roots,b) ← takeMany w r b
        if b.length ≠ size then none else
          let (cs,rest) ← scan w n b
          if rest.isEmpty then some (roots,cs) else none
  | _ => none

def fits (w z : Nat) (roots : List Nat) (cs : List Record) : Prop :=
  0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 ∧ cs.length < 256^w ∧ roots.length < 256^w ∧
  (cs.flatMap (wire w)).length < 256^z ∧ (∀ x ∈ roots, x < 256^w) ∧
  (∀ c ∈ cs, valid w c)

theorem minSize (w : Nat) (cs : List Record) :
    2*cs.length ≤ (cs.flatMap (wire w)).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have : 2 ≤ (wire w c).length := by simp [wire]
    omega

theorem manySize (w : Nat) (roots : List Nat) (pos : 0 < w) :
    roots.length ≤ (many w roots).length := by
  cases w with
  | zero => omega
  | succ w =>
    induction roots with
    | nil => simp [many]
    | cons r rs ih => simp [many,emit] at *; omega

theorem roundtrip (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : fits w z roots cs) : unpack (pack w z roots cs) = some (roots,cs) := by
  obtain ⟨p,q,s,t,n,r,size,rf,cf⟩ := ok
  have zero : 0 < 256^w := by omega
  have h := records w cs [] cf
  rw [List.append_nil] at h
  have a := manySize w roots p
  have b := minSize w cs
  have h1 : ¬ roots.length > (many w roots).length + (cs.flatMap (wire w)).length := by omega
  have h2 : ¬ cs.length > (cs.flatMap (wire w)).length / 2 := by omega
  simp only [pack,List.cons_append,List.nil_append,unpack]
  simp [-List.length_flatMap,Nat.ne_of_gt p,Nat.ne_of_gt s,Nat.not_lt.mpr q,Nat.not_lt.mpr t,word _ _ n,
    word _ _ r,word _ _ zero,word _ _ size,sequence w roots _ rf,h,h1,h2]

end Cells.Wide

namespace Cells.Wide

theorem semantic (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : fits w z roots cs) (observe : List Nat × List Record → α) :
    (unpack (pack w z roots cs)).map observe = some (observe (roots,cs)) := by
  rw [roundtrip w z roots cs ok]
  rfl

theorem witness : unpack (pack 2 3 [1,0] shared) = some ([1,0],shared) ∧
    consume 2 [1] = none ∧ consume 2 [1,0] = some (256,[]) := by decide

end Cells.Wide
#print axioms Cells.Wide.word
#print axioms Cells.Wide.bytes
#print axioms Cells.Wide.sequence
#print axioms Cells.Wide.record
#print axioms Cells.Wide.records
#print axioms Cells.Wide.minSize
#print axioms Cells.Wide.manySize
#print axioms Cells.Wide.roundtrip
#print axioms Cells.Wide.semantic
#print axioms Cells.Wide.witness

namespace Cells.Wide

theorem manyBytes (w : Nat) (xs : List Nat) : ∀ b ∈ many w xs, b < 256 := by
  intro b hb
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hb
  exact bytes w x b h

theorem byteRange (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : fits w z roots cs) : ∀ b ∈ pack w z roots cs, b < 256 := by
  obtain ⟨_,hw,_,hz,_,_,_,_,cf⟩ := ok
  intro b hb
  simp only [pack,List.mem_append] at hb
  rcases hb with h|h|h|h|h|h|h
  · simp at h; omega
  · exact bytes _ _ _ h
  · exact bytes _ _ _ h
  · exact bytes _ _ _ h
  · exact bytes _ _ _ h
  · exact manyBytes _ _ _ h
  · obtain ⟨c,hc,hin⟩ := List.mem_flatMap.mp h
    obtain ⟨n,_,k,p⟩ := (cf c hc).1
    simp only [wire,List.mem_cons,List.mem_append] at hin
    rcases hin with t|t|t|t
    · cases he : c.special <;> simp [he] at t <;> omega
    · omega
    · exact p b t
    · exact manyBytes _ _ _ t

theorem byteRoundtrip (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : fits w z roots cs) :
    unpack (((pack w z roots cs).map UInt8.ofNat).map UInt8.toNat) = some (roots,cs) := by
  rw [List.map_map]
  have h : (pack w z roots cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (pack w z roots cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange w z roots cs ok b hb)]
  rw [h,List.map_id]
  exact roundtrip w z roots cs ok

end Cells.Wide
#print axioms Cells.Wide.manyBytes
#print axioms Cells.Wide.byteRange
#print axioms Cells.Wide.byteRoundtrip

namespace Cells.Frame
open Wide

def crcByte (v : UInt32) (b : Nat) : UInt32 := Id.run do
  let mut r := v ^^^ b.toUInt32
  for _ in [0:8] do
    r := if r &&& 1 == 0 then r >>> 1 else (r >>> 1) ^^^ 0x82f63b78
  return r

def checksum (data : List Nat) :=
  let x := (data.foldl crcByte 0xffffffff) ^^^ 0xffffffff
  (emit 4 x.toNat).reverse

#guard checksum [49,50,51,52,53,54,55,56,57] == [131,146,6,227]

def offsets (w z atByte : Nat) : List Record → List Nat
  | [] => []
  | c::cs =>
    let next := atByte + (wire w c).length
    emit z next ++ offsets w z next cs

theorem emitLength (w x : Nat) : (emit w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [emit,ih]

theorem indexLength (w z base : Nat) (cs : List Record) :
    (offsets w z base cs).length = cs.length*z := by
  induction cs generalizing base with
  | nil => simp [offsets]
  | cons c cs ih => simp [offsets,emitLength,ih,Nat.add_mul,Nat.add_comm]

def flag (idx crc : Bool) (w : Nat) := idx.toNat*128 + crc.toNat*64 + w

def frame (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record) :=
  let body := cs.flatMap (wire w)
  let index := if idx then offsets w z 0 cs else []
  let raw := [181,238,156,114,flag idx crc w,z] ++ (emit w cs.length ++
    (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
      (many w roots ++ (index ++ body))))))
  if crc then raw ++ checksum raw else raw

-- Decode counts and body, then compare the regenerated envelope including
-- every index entry and checksum byte. Check sizes before traversing lists.
def candidate (idx : Bool) (w z : Nat) (raw : List Nat) : Option (List Nat × List Record) := do
  let (n,b) ← consume w (raw.drop 6)
  let (r,b) ← consume w b
  let (_,b) ← consume w b
  let (size,b) ← consume z b
  if r > b.length then none else
    let (roots,b) ← takeMany w r b
    let data := b.drop (if idx then n*z else 0)
    if n > data.length/2 then none else
      let (cs,rest) ← Wide.scan w n data
      if data.length = size + rest.length then some (roots,cs) else none

def parse (idx crc : Bool) (w z : Nat) (raw : List Nat) :=
  match candidate idx w z raw with
  | some (roots,cs) => if frame idx crc w z roots cs = raw then some (roots,cs) else none
  | none => none

theorem exactFrame (idx crc : Bool) (w z : Nat) (raw roots : List Nat) (cs : List Record)
    (ok : parse idx crc w z raw = some (roots,cs)) :
    frame idx crc w z roots cs = raw := by
  unfold parse at ok
  split at ok
  · split at ok
    · simp at ok; obtain ⟨rfl,rfl⟩ := ok; assumption
    · contradiction
  · contradiction

theorem readBody (idx : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (flags : Nat) (tail : List Nat) (ok : Wide.fits w z roots cs) :
    let body := cs.flatMap (wire w)
    let table := if idx then offsets w z 0 cs else []
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++ (emit w roots.length ++
      (emit w 0 ++ (emit z body.length ++ (many w roots ++ (table ++ (body ++ tail)))))))
    candidate idx w z raw = some (roots,cs) := by
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have zero : 0 < 256^w := by omega
  have a := manySize w roots p
  have b := minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  cases idx <;> simp [-List.length_flatMap,-List.append_assoc,candidate,word _ _ n,
    word _ _ r,word _ _ zero,word _ _ size,sequence w roots _ rf,
    Wide.records w cs tail cf,h2,← indexLength w z 0 cs,drop]
  all_goals omega

theorem roundtrip (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) :
    parse idx crc w z (frame idx crc w z roots cs) = some (roots,cs) := by
  have h : candidate idx w z (frame idx crc w z roots cs) = some (roots,cs) := by
    let body := cs.flatMap (wire w)
    let index := if idx then offsets w z 0 cs else []
    let tagged := [181,238,156,114,flag idx true w,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (index ++ body))))))
    cases crc
    · simpa only [frame,Bool.false_eq_true,ite_false,List.append_nil] using
        readBody idx w z roots cs (flag idx false w) [] ok
    · simpa only [frame,ite_true,List.append_assoc] using
        readBody idx w z roots cs (flag idx true w) (checksum tagged) ok
  simp [parse,h]

end Cells.Frame
#print axioms Cells.Frame.emitLength
#print axioms Cells.Frame.indexLength
#print axioms Cells.Frame.exactFrame
#print axioms Cells.Frame.readBody
#print axioms Cells.Frame.roundtrip

namespace Cells.Frame
open Wide

theorem offsetBytes (w z base : Nat) (cs : List Record) :
    ∀ b ∈ offsets w z base cs, b < 256 := by
  induction cs generalizing base with
  | nil => simp [offsets]
  | cons c cs ih =>
    intro b hb
    simp only [offsets,List.mem_append] at hb
    rcases hb with h|h
    · exact bytes _ _ _ h
    · exact ih _ b h

theorem envelopeBytes (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) (flags : Nat) (index : List Nat)
    (flagOk : flags < 256) (indexOk : ∀ x ∈ index, x < 256) :
    let body := cs.flatMap (wire w)
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (index ++ body))))))
    ∀ b ∈ (if crc then raw ++ checksum raw else raw), b < 256 := by
  have hz := ok.2.2.2.1
  intro body raw
  have core : ∀ b ∈ raw, b < 256 := by
    intro b hb
    simp only [raw,List.mem_append] at hb
    rcases hb with h|h|h|h|h|h|h|h
    · simp at h; omega
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact manyBytes _ _ _ h
    · exact indexOk _ h
    · apply Wide.byteRange _ _ _ _ ok
      simp only [Wide.pack,List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  intro b hb
  change b ∈ (if crc then raw ++ checksum raw else raw) at hb
  split at hb
  · rcases List.mem_append.mp hb with h|h
    · exact core b h
    · exact bytes _ _ _ (List.mem_reverse.mp h)
  · exact core b hb

theorem byteRange (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) : ∀ b ∈ frame idx crc w z roots cs, b < 256 := by
  have hw := ok.2.1
  have flagOk : flag idx crc w < 256 := by cases idx <;> cases crc <;> simp [flag] <;> omega
  have indexOk : ∀ x ∈ (if idx then offsets w z 0 cs else []), x < 256 := by
    split
    · exact offsetBytes _ _ _ _
    · simp
  exact envelopeBytes crc w z roots cs ok _ _ flagOk indexOk

theorem byteRoundtrip (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) :
    parse idx crc w z (((frame idx crc w z roots cs).map UInt8.ofNat).map UInt8.toNat) =
      some (roots,cs) := by
  rw [List.map_map]
  have h : (frame idx crc w z roots cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (frame idx crc w z roots cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange idx crc w z roots cs ok b hb)]
  rw [h,List.map_id]
  exact roundtrip idx crc w z roots cs ok

end Cells.Frame
#print axioms Cells.Frame.offsetBytes
#print axioms Cells.Frame.byteRange
#print axioms Cells.Frame.byteRoundtrip

namespace Cells.Cache
open Wide Frame

-- Cell identity is the serialized index. Count duplicate roots and edges.
def entry (atByte uses : Nat) := 2*atByte + if uses > 1 then 1 else 0

theorem entryFields (atByte uses : Nat) :
    entry atByte uses / 2 = atByte ∧ (entry atByte uses % 2 = 1 ↔ uses > 1) := by
  unfold entry
  split <;> omega

def entries (w : Nat) (refs : List Nat) (i base : Nat) : List Record → List Nat
  | [] => []
  | c::cs =>
    let next := base + (wire w c).length
    entry next (refs.count i) :: entries w refs (i+1) next cs

theorem entriesLength (w : Nat) (refs : List Nat) (i base : Nat) (cs : List Record) :
    (entries w refs i base cs).length = cs.length := by
  induction cs generalizing i base with
  | nil => rfl
  | cons c cs ih => simp [entries,ih]

def table (w : Nat) (roots : List Nat) (cs : List Record) :=
  entries w (roots ++ cs.flatMap Record.refs) 0 0 cs

def frame (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record) :=
  let body := cs.flatMap (wire w)
  let index := many z (table w roots cs)
  let raw := [181,238,156,114,flag true crc w + 32,z] ++ (emit w cs.length ++
    (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
      (many w roots ++ (index ++ body))))))
  if crc then raw ++ checksum raw else raw

def parse (crc : Bool) (w z : Nat) (raw : List Nat) := do
  let (roots,cs) ← candidate true w z raw
  if (table w roots cs).all (· < 256^z) && frame crc w z roots cs == raw
    then some (roots,cs) else none

theorem exactFrame (crc : Bool) (w z : Nat) (raw roots : List Nat) (cs : List Record)
    (ok : parse crc w z raw = some (roots,cs)) :
    frame crc w z roots cs = raw ∧ ∀ x ∈ table w roots cs, x < 256^z := by
  unfold parse at ok
  cases h : candidate true w z raw with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨rs,ds⟩ := pair
    simp [h] at ok
    obtain ⟨⟨p,q⟩,rfl,rfl⟩ := ok
    exact ⟨q,p⟩

theorem indexLength (w z : Nat) (roots : List Nat) (cs : List Record) :
    (many z (table w roots cs)).length = cs.length*z := by
  have h : ∀ xs : List Nat, (many z xs).length = xs.length*z := by
    intro xs
    induction xs with
    | nil => simp [many]
    | cons x xs ih => simp [many,emitLength] at *; simp [ih,Nat.add_mul,Nat.add_comm]
  rw [h,table,entriesLength]

theorem readBody (w z : Nat) (roots : List Nat) (cs : List Record)
    (flags : Nat) (tail : List Nat) (ok : Wide.fits w z roots cs) :
    let body := cs.flatMap (wire w)
    let idx := many z (table w roots cs)
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++ (emit w roots.length ++
      (emit w 0 ++ (emit z body.length ++ (many w roots ++ (idx ++ (body ++ tail)))))))
    candidate true w z raw = some (roots,cs) := by
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have zero : 0 < 256^w := by omega
  have a := manySize w roots p
  have b := minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  simp [-List.length_flatMap,-List.append_assoc,candidate,word _ _ n,
    word _ _ r,word _ _ zero,word _ _ size,sequence w roots _ rf,
    Wide.records w cs tail cf,h2,← indexLength w z roots cs,drop]
  all_goals omega

theorem roundtrip (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) (bound : ∀ x ∈ table w roots cs, x < 256^z) :
    parse crc w z (frame crc w z roots cs) = some (roots,cs) := by
  have h : candidate true w z (frame crc w z roots cs) = some (roots,cs) := by
    let body := cs.flatMap (wire w)
    let idx := many z (table w roots cs)
    let tagged := [181,238,156,114,flag true true w + 32,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (idx ++ body))))))
    cases crc
    · simpa only [frame,Bool.false_eq_true,ite_false,List.append_nil] using
        readBody w z roots cs (flag true false w + 32) [] ok
    · simpa only [frame,ite_true,List.append_assoc] using
        readBody w z roots cs (flag true true w + 32) (checksum tagged) ok
  simp [parse,h]
  exact bound

theorem byteRange (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) : ∀ b ∈ frame crc w z roots cs, b < 256 := by
  have hw := ok.2.1
  have hf : flag true crc w + 32 < 256 := by cases crc <;> simp [flag] <;> omega
  exact envelopeBytes crc w z roots cs ok _ _ hf (manyBytes _ _)

theorem byteRoundtrip (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Record)
    (ok : Wide.fits w z roots cs) (bound : ∀ x ∈ table w roots cs, x < 256^z) :
    parse crc w z (((frame crc w z roots cs).map UInt8.ofNat).map UInt8.toNat) =
      some (roots,cs) := by
  rw [List.map_map]
  have h : (frame crc w z roots cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (frame crc w z roots cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange crc w z roots cs ok b hb)]
  rw [h,List.map_id]
  exact roundtrip crc w z roots cs ok bound

end Cells.Cache
#print axioms Cells.Cache.entryFields
#print axioms Cells.Cache.entriesLength
#print axioms Cells.Cache.exactFrame
#print axioms Cells.Cache.indexLength
#print axioms Cells.Cache.readBody
#print axioms Cells.Cache.roundtrip
#print axioms Cells.Frame.envelopeBytes
#print axioms Cells.Cache.byteRange
#print axioms Cells.Cache.byteRoundtrip

namespace Cells.Legacy
open Wide Frame

-- These two indexed headers have one implicit root (zero).
def tag (crc : Bool) : List Nat :=
  if crc then [172,195,167,40] else [104,255,101,243]

def header (crc : Bool) (high w z : Nat) (cs : List Record) :=
  tag crc ++ [high*8+w,z] ++ (emit w cs.length ++ (emit w 1 ++
    (emit w 0 ++ emit z (cs.flatMap (wire w)).length)))

def payload (w z : Nat) (cs : List Record) :=
  offsets w z 0 cs ++ cs.flatMap (wire w)

def frame (crc : Bool) (high w z : Nat) (cs : List Record) :=
  let data := header crc high w z cs ++ payload w z cs
  if crc then data ++ checksum data else data

-- Restore the implicit root at the start of the index for the shared
-- candidate scanner. The final comparison includes the original magic.
def expand (w z : Nat) (raw : List Nat) :=
  let i := 6+3*w+z
  raw.take i ++ (emit w 0 ++ raw.drop i)

def parse (crc : Bool) (high w z : Nat) (raw : List Nat) := do
  let (rs,cs) ← candidate true w z (expand w z raw)
  if rs == [0] && frame crc high w z cs == raw then some (rs,cs) else none

theorem exactFrame (crc : Bool) (high w z : Nat) (raw roots : List Nat) (cs : List Record)
    (ok : parse crc high w z raw = some (roots,cs)) :
    roots = [0] ∧ frame crc high w z cs = raw := by
  unfold parse at ok
  cases h : candidate true w z (expand w z raw) with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨rs,ds⟩ := pair
    simp [h] at ok
    obtain ⟨p,rfl,rfl⟩ := ok
    exact p

theorem insertRoot (crc : Bool) (high w z : Nat) (cs : List Record) (tail : List Nat) :
    expand w z (header crc high w z cs ++ tail) =
      header crc high w z cs ++ (emit w 0 ++ tail) := by
  have h : (header crc high w z cs).length = 6+3*w+z := by
    cases crc <;> simp [header,tag,emitLength] <;> omega
  simp [expand,← h]

theorem readBody (crc : Bool) (high w z : Nat) (cs : List Record)
    (tail : List Nat) (ok : Wide.fits w z [0] cs) :
    candidate true w z (expand w z (header crc high w z cs ++ (payload w z cs ++ tail))) =
      some ([0],cs) := by
  rw [insertRoot]
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have one : 1 < 256^w := r
  have zero : 0 < 256^w := by omega
  have b := minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  have count := emitLength w 0
  cases crc <;> simp [-List.length_flatMap,header,tag,payload,List.append_assoc] <;>
    simp [-List.length_flatMap,-List.append_assoc,candidate,word _ _ n,
      word _ _ one,word _ _ zero,word _ _ size,takeMany,Wide.records w cs tail cf,h2,
      ← Frame.indexLength w z 0 cs,drop]
  all_goals intro h; rw [h] at count; simp at count; omega

theorem roundtrip (crc : Bool) (high w z : Nat) (cs : List Record)
    (ok : Wide.fits w z [0] cs) :
    parse crc high w z (frame crc high w z cs) = some ([0],cs) := by
  have h : candidate true w z (expand w z (frame crc high w z cs)) = some ([0],cs) := by
    cases crc
    · simpa [frame] using readBody false high w z cs [] ok
    · simpa [frame,List.append_assoc] using readBody true high w z cs
        (checksum (header true high w z cs ++ payload w z cs)) ok
  simp [parse,h]

end Cells.Legacy
#print axioms Cells.Legacy.exactFrame
#print axioms Cells.Legacy.insertRoot
#print axioms Cells.Legacy.readBody
#print axioms Cells.Legacy.roundtrip

namespace Cells.Legacy
open Wide Frame

theorem byteRange (crc : Bool) (high w z : Nat) (cs : List Record)
    (bits : high < 32) (ok : Wide.fits w z [0] cs) :
    ∀ b ∈ frame crc high w z cs, b < 256 := by
  have hw := ok.2.1
  have hz := ok.2.2.2.1
  have h : ∀ b ∈ header crc high w z cs ++ payload w z cs, b < 256 := by
    intro b hb
    simp only [header,payload,List.mem_append] at hb
    rcases hb with ((h|h)|h|h|h|h)|(h|h)
    · cases crc <;> simp [tag] at h <;> omega
    · simp at h; omega
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact offsetBytes _ _ _ _ _ h
    · apply Wide.byteRange _ _ _ _ ok
      simp only [Wide.pack,List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  intro b hb
  unfold frame at hb
  dsimp only at hb
  split at hb
  · rcases List.mem_append.mp hb with left|right
    · exact h _ left
    · exact bytes _ _ _ (List.mem_reverse.mp right)
  · exact h _ hb

theorem byteRoundtrip (crc : Bool) (high w z : Nat) (cs : List Record)
    (bits : high < 32) (ok : Wide.fits w z [0] cs) :
    parse crc high w z (((frame crc high w z cs).map UInt8.ofNat).map UInt8.toNat) =
      some ([0],cs) := by
  rw [List.map_map]
  have h : (frame crc high w z cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (frame crc high w z cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange crc high w z cs bits ok b hb)]
  rw [h,List.map_id]
  exact roundtrip crc high w z cs ok

end Cells.Legacy
#print axioms Cells.Legacy.byteRange
#print axioms Cells.Legacy.byteRoundtrip

namespace Cells.Legacy

def decode (crc : Bool) (raw : List Nat) :=
  let flag := raw[4]?.getD 0
  parse crc (flag/8) (flag%8) (raw[5]?.getD 0) raw

theorem decodeFrame (crc : Bool) (high w z : Nat) (cs : List Record)
    (ok : Wide.fits w z [0] cs) :
    decode crc (frame crc high w z cs) = some ([0],cs) := by
  have hw := ok.2.1
  have flag : (frame crc high w z cs)[4]?.getD 0 = high*8+w := by
    cases crc <;> simp [frame,header,tag]
  have offset : (frame crc high w z cs)[5]?.getD 0 = z := by
    cases crc <;> simp [frame,header,tag]
  unfold decode
  rw [flag,offset]
  dsimp only
  rw [show (high*8+w)/8 = high by omega,show (high*8+w)%8 = w by omega]
  exact roundtrip crc high w z cs ok

end Cells.Legacy
#print axioms Cells.Legacy.decodeFrame

namespace Cells

def shape (tag bits refs : Nat) : Bool :=
  match tag with
  | 2 => bits == 264 && refs == 0
  | 3 => bits == 280 && refs == 1
  | 4 => bits == 552 && refs == 2
  | _ => false

theorem shape_iff (tag bits refs : Nat) :
    shape tag bits refs = true ↔
      (tag = 2 ∧ bits = 264 ∧ refs = 0) ∨
      (tag = 3 ∧ bits = 280 ∧ refs = 1) ∨
      (tag = 4 ∧ bits = 552 ∧ refs = 2) := by
  unfold shape
  split <;> simp_all

def Record.layout (c : Record) : Bool :=
  !c.special || (!c.odd &&
    shape (c.payload.headD 0) (8*c.payload.length) c.refs.length)

theorem layout_iff (c : Record) (h : c.special = true) :
    c.layout = true ↔ c.odd = false ∧
      ((c.payload.headD 0 = 2 ∧ c.payload.length = 33 ∧ c.refs.length = 0) ∨
       (c.payload.headD 0 = 3 ∧ c.payload.length = 35 ∧ c.refs.length = 1) ∨
       (c.payload.headD 0 = 4 ∧ c.payload.length = 69 ∧ c.refs.length = 2)) := by
  have lib : 8*c.payload.length = 264 ↔ c.payload.length = 33 := by omega
  have proof : 8*c.payload.length = 280 ↔ c.payload.length = 35 := by omega
  have update : 8*c.payload.length = 552 ↔ c.payload.length = 69 := by omega
  simp [Record.layout, h, shape_iff, lib, proof, update]

theorem layout_roundtrip (cs : List Record) (ok : ∀ c ∈ cs, c.valid) :
    (unpack (pack cs)).map (fun xs => xs.all Record.layout) =
      some (cs.all Record.layout) := by
  rw [roundtrip cs ok]
  rfl

end Cells
#print axioms Cells.shape_iff
#print axioms Cells.layout_iff
#print axioms Cells.layout_roundtrip

namespace Cells

-- Each supplied observation is a level-zero representation hash followed
-- by the two-byte depth. The record groups hashes before depths.
def childMatches (table : List Nat) (c : Record) (j target : Nat) : Bool :=
  let digest := (c.payload.drop (1 + 32*j)).take 32
  let depth := (c.payload.drop (1 + 32*c.refs.length + 2*j)).take 2
  let child := table.drop (34*target)
  decide (34*target + 34 ≤ table.length) &&
    digest == child.take 32 && depth == (child.drop 32).take 2

def childrenMatch (table : List Nat) (c : Record) : Bool :=
  !c.special || c.refs.zipIdx.all (fun (target,j) => childMatches table c j target)

theorem child_fields (table : List Nat) (c : Record) (j t : Nat)
    (ok : childMatches table c j t = true) :
    34*t + 34 ≤ table.length ∧
    (c.payload.drop (1 + 32*j)).take 32 = (table.drop (34*t)).take 32 ∧
    (c.payload.drop (1 + 32*c.refs.length + 2*j)).take 2 =
      ((table.drop (34*t)).drop 32).take 2 := by
  simp [childMatches, and_assoc] at ok
  simpa using ok

theorem proof_child (table : List Nat) (c : Record) (t : Nat)
    (special : c.special = true) (refs : c.refs = [t]) :
    childrenMatch table c = childMatches table c 0 t := by
  simp [childrenMatch, special, refs, List.zipIdx]

theorem update_children (table : List Nat) (c : Record) (x y : Nat)
    (special : c.special = true) (refs : c.refs = [x,y]) :
    childrenMatch table c = (childMatches table c 0 x && childMatches table c 1 y) := by
  simp [childrenMatch, special, refs, List.zipIdx]

end Cells
#print axioms Cells.child_fields
#print axioms Cells.proof_child
#print axioms Cells.update_children

namespace Cells.Stored

-- A compact root carries its representation hash followed by its depth.
-- The independent observation table supplies the expected 34 bytes.
def insertRoot (obs : List Nat) : List Nat → List Nat
  | 181::238::156::114::1::1::n::1::0::size::0::a::b::tail =>
    [181,238,156,114,1,1,n,1,0,size+34,0,a+16,b] ++ obs ++ tail
  | _ => []

def stripRoot (obs : List Nat) : List Nat → Option (List Nat)
  | 181::238::156::114::1::1::n::1::0::size::0::a::b::tail =>
    if obs.length = 34 ∧ 34 ≤ size ∧ 16 ≤ a ∧ a < 32 ∧ tail.take 34 = obs then
      some ([181,238,156,114,1,1,n,1,0,size-34,0,a-16,b] ++ tail.drop 34)
    else none
  | _ => none

theorem strip_insert (obs : List Nat) (c : Record) (cs : List Record)
    (h : obs.length = 34) (ok : c.valid) :
    stripRoot obs (insertRoot obs (pack (c::cs))) = some (pack (c::cs)) := by
  have bound : c.special.toNat*8 + c.refs.length < 16 := by
    have := ok.1
    cases c.special <;> simp <;> omega
  have take (rest : List Nat) : (obs ++ rest).take 34 = obs := by
    rw [← h, List.take_left]
  have drop (rest : List Nat) : (obs ++ rest).drop 34 = rest := by
    rw [← h, List.drop_left]
  simp [pack,encode,Record.wire,insertRoot,stripRoot,h,take,drop,bound]

theorem unpack_insert (obs : List Nat) (c : Record) (cs : List Record)
    (h : obs.length = 34) (ok : ∀ r ∈ c::cs, r.valid) :
    (stripRoot obs (insertRoot obs (pack (c::cs)))).bind unpack = some (c::cs) := by
  rw [strip_insert obs c cs h (ok c (by simp))]
  exact roundtrip _ ok

theorem exact (obs raw restored : List Nat) (h : stripRoot obs raw = some restored) :
    obs.length = 34 ∧ insertRoot obs restored = raw := by
  unfold stripRoot at h
  split at h
  · split at h
    · rename_i good
      obtain ⟨len,size,tag,_,bytes⟩ := good
      cases h
      refine ⟨len, ?_⟩
      rw [← bytes]
      simp [insertRoot, Nat.sub_add_cancel size, Nat.sub_add_cancel tag]
    · contradiction
  · contradiction

end Cells.Stored
#print axioms Cells.Stored.strip_insert
#print axioms Cells.Stored.unpack_insert
#print axioms Cells.Stored.exact

namespace Cells.Marked
open Wide

-- Level-zero metadata travels with a record, before its payload.
abbrev Item := Record × List Nat

def valid (w : Nat) (x : Item) :=
  Wide.valid w x.1 ∧ (x.2 = [] ∨ x.2.length = 34) ∧ (∀ b ∈ x.2, b < 256)

def wire (w : Nat) (x : Item) :=
  let c := x.1
  let tag := c.special.toNat*8 + c.refs.length
  (if x.2.isEmpty then tag else tag + 16) :: (2*c.payload.length-c.odd.toNat) ::
    (x.2 ++ (c.payload ++ many w c.refs))

def read (w : Nat) : List Nat → Option (Item × List Nat)
  | a::b::tail => do
    if a < 16 then
      let (c,rest) ← Wide.read w (a::b::tail)
      pure ((c,[]),rest)
    else
      let (c,rest) ← Wide.read w ((a-16)::b::tail.drop 34)
      pure ((c,tail.take 34),rest)
  | _ => none

theorem record (w : Nat) (x : Item) (tail : List Nat) (ok : valid w x) :
    read w (wire w x ++ tail) = some (x,tail) := by
  obtain ⟨c,obs⟩ := x
  obtain ⟨h,hs,_⟩ := ok
  have bound : c.special.toNat*8 + c.refs.length < 16 := by
    have a : c.refs.length ≤ 4 := h.1.1
    cases c.special <;> simp <;> omega
  have raw := Wide.record w c tail h
  simp only [Wide.wire,List.cons_append] at raw
  rcases hs with empty | len
  · change obs = [] at empty
    simp only [wire,empty,List.isEmpty_nil,ite_true,List.nil_append,List.cons_append,read,
      bound,raw]
    rfl
  · change obs.length = 34 at len
    have ne : obs.isEmpty = false := by simp; intro h; simp [h] at len
    have take (rest : List Nat) : (obs ++ rest).take 34 = obs := by rw [← len,List.take_left]
    have drop (rest : List Nat) : (obs ++ rest).drop 34 = rest := by rw [← len,List.drop_left]
    have large : ¬ c.special.toNat*8+c.refs.length+16 < 16 := by omega
    simp only [wire,ne,Bool.false_eq_true,ite_false,List.cons_append,List.append_assoc,read,
      large,Nat.add_sub_cancel,take,drop]
    simp only [List.append_assoc] at raw
    rw [raw]
    rfl

def scan (w : Nat) : Nat → List Nat → Option (List Item × List Nat)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (c,rest) ← read w bs
    let (cs,tail) ← scan w n rest
    pure (c::cs,tail)

theorem records (w : Nat) (cs : List Item) (tail : List Nat) (ok : ∀ c ∈ cs, valid w c) :
    scan w cs.length (cs.flatMap (wire w) ++ tail) = some (cs,tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at ok
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,scan]
    rw [record w c _ ok.1]
    simp [ih ok.2]

def fits (w z : Nat) (roots : List Nat) (cs : List Item) : Prop :=
  0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 ∧ cs.length < 256^w ∧ roots.length < 256^w ∧
  (cs.flatMap (wire w)).length < 256^z ∧ (∀ x ∈ roots, x < 256^w) ∧
  (∀ c ∈ cs, valid w c)

theorem minSize (w : Nat) (cs : List Item) :
    2*cs.length ≤ (cs.flatMap (wire w)).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have : 2 ≤ (wire w c).length := by simp [wire]
    omega

def offsets (w z atByte : Nat) : List Item → List Nat
  | [] => []
  | c::cs =>
    let next := atByte + (wire w c).length
    emit z next ++ offsets w z next cs

theorem indexLength (w z base : Nat) (cs : List Item) :
    (offsets w z base cs).length = cs.length*z := by
  induction cs generalizing base with
  | nil => simp [offsets]
  | cons c cs ih => simp [offsets,Frame.emitLength,ih,Nat.add_mul,Nat.add_comm]

def frame (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Item) :=
  let body := cs.flatMap (wire w)
  let index := if idx then offsets w z 0 cs else []
  let raw := [181,238,156,114,Frame.flag idx crc w,z] ++ (emit w cs.length ++
    (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
      (many w roots ++ (index ++ body))))))
  if crc then raw ++ Frame.checksum raw else raw

-- Decode counts and body, then compare the regenerated envelope including
-- every index entry and checksum byte. Check sizes before traversing lists.
def candidate (idx : Bool) (w z : Nat) (raw : List Nat) : Option (List Nat × List Item) := do
  let (n,b) ← consume w (raw.drop 6)
  let (r,b) ← consume w b
  let (_,b) ← consume w b
  let (size,b) ← consume z b
  if r > b.length then none else
    let (roots,b) ← takeMany w r b
    let data := b.drop (if idx then n*z else 0)
    if n > data.length/2 then none else
      let (cs,rest) ← scan w n data
      if data.length = size + rest.length then some (roots,cs) else none

def parse (idx crc : Bool) (w z : Nat) (raw : List Nat) :=
  match candidate idx w z raw with
  | some (roots,cs) => if frame idx crc w z roots cs = raw then some (roots,cs) else none
  | none => none

theorem exactFrame (idx crc : Bool) (w z : Nat) (raw roots : List Nat) (cs : List Item)
    (ok : parse idx crc w z raw = some (roots,cs)) :
    frame idx crc w z roots cs = raw := by
  unfold parse at ok
  split at ok
  · split at ok
    · simp at ok; obtain ⟨rfl,rfl⟩ := ok; assumption
    · contradiction
  · contradiction

theorem readBody (idx : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (flags : Nat) (tail : List Nat) (ok : fits w z roots cs) :
    let body := cs.flatMap (wire w)
    let table := if idx then offsets w z 0 cs else []
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++ (emit w roots.length ++
      (emit w 0 ++ (emit z body.length ++ (many w roots ++ (table ++ (body ++ tail)))))))
    candidate idx w z raw = some (roots,cs) := by
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have zero : 0 < 256^w := by omega
  have a := manySize w roots p
  have b := minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  cases idx <;> simp [-List.length_flatMap,-List.append_assoc,candidate,word _ _ n,
    word _ _ r,word _ _ zero,word _ _ size,sequence w roots _ rf,
    records w cs tail cf,h2,← indexLength w z 0 cs,drop]
  all_goals omega

theorem roundtrip (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (ok : fits w z roots cs) :
    parse idx crc w z (frame idx crc w z roots cs) = some (roots,cs) := by
  have h : candidate idx w z (frame idx crc w z roots cs) = some (roots,cs) := by
    let body := cs.flatMap (wire w)
    let index := if idx then offsets w z 0 cs else []
    let tagged := [181,238,156,114,Frame.flag idx true w,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (index ++ body))))))
    cases crc
    · simpa only [frame,Bool.false_eq_true,ite_false,List.append_nil] using
        readBody idx w z roots cs (Frame.flag idx false w) [] ok
    · simpa only [frame,ite_true,List.append_assoc] using
        readBody idx w z roots cs (Frame.flag idx true w) (Frame.checksum tagged) ok
  simp [parse,h]


def metadataOk (table : List Nat) (x : Item) (i : Nat) : Bool :=
  x.2.isEmpty || (decide (x.2.length = 34) && x.2 == (table.drop (34*i)).take 34)

theorem matched (table : List Nat) (x : Item) (i : Nat) (h : metadataOk table x i = true)
    (stored : x.2 ≠ []) :
    x.2.length = 34 ∧ x.2 = (table.drop (34*i)).take 34 := by
  simpa [metadataOk,stored] using h

theorem offsetBytes (w z base : Nat) (cs : List Item) :
    ∀ b ∈ offsets w z base cs, b < 256 := by
  induction cs generalizing base with
  | nil => simp [offsets]
  | cons c cs ih =>
    intro b hb
    simp only [offsets,List.mem_append] at hb
    rcases hb with h|h
    · exact bytes _ _ _ h
    · exact ih _ b h

theorem envelopeBytes (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (ok : fits w z roots cs) (flags : Nat) (index : List Nat)
    (flagOk : flags < 256) (indexOk : ∀ x ∈ index, x < 256) :
    let body := cs.flatMap (wire w)
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (index ++ body))))))
    ∀ b ∈ (if crc then raw ++ Frame.checksum raw else raw), b < 256 := by
  have hz := ok.2.2.2.1
  intro body raw
  have core : ∀ b ∈ raw, b < 256 := by
    intro b hb
    simp only [raw,List.mem_append] at hb
    rcases hb with h|h|h|h|h|h|h|h
    · simp at h; omega
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact manyBytes _ _ _ h
    · exact indexOk _ h
    · obtain ⟨x,hx,hin⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨⟨n,_,k,p⟩,_⟩,_,metadata⟩ := ok.2.2.2.2.2.2.2.2 x hx
      simp only [wire,List.mem_cons,List.mem_append] at hin
      rcases hin with t|t|t|t|t
      · split at t <;> cases he : x.1.special <;> simp [he] at t <;> omega
      · omega
      · exact metadata b t
      · exact p b t
      · exact manyBytes _ _ _ t
  intro b hb
  change b ∈ (if crc then raw ++ Frame.checksum raw else raw) at hb
  split at hb
  · rcases List.mem_append.mp hb with h|h
    · exact core b h
    · exact bytes _ _ _ (List.mem_reverse.mp h)
  · exact core b hb

theorem byteRange (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (ok : fits w z roots cs) : ∀ b ∈ frame idx crc w z roots cs, b < 256 := by
  have hw := ok.2.1
  have flagOk : Frame.flag idx crc w < 256 := by cases idx <;> cases crc <;> simp [Frame.flag] <;> omega
  have indexOk : ∀ x ∈ (if idx then offsets w z 0 cs else []), x < 256 := by
    split
    · exact offsetBytes _ _ _ _
    · simp
  exact envelopeBytes crc w z roots cs ok _ _ flagOk indexOk

theorem byteRoundtrip (idx crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (ok : fits w z roots cs) :
    parse idx crc w z (((frame idx crc w z roots cs).map UInt8.ofNat).map UInt8.toNat) =
      some (roots,cs) := by
  rw [List.map_map]
  have h : (frame idx crc w z roots cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (frame idx crc w z roots cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange idx crc w z roots cs ok b hb)]
  rw [h,List.map_id]
  exact roundtrip idx crc w z roots cs ok

end Cells.Marked
#print axioms Cells.Marked.record
#print axioms Cells.Marked.records
#print axioms Cells.Marked.minSize
#print axioms Cells.Marked.indexLength
#print axioms Cells.Marked.exactFrame
#print axioms Cells.Marked.readBody
#print axioms Cells.Marked.roundtrip
#print axioms Cells.Marked.matched
#print axioms Cells.Marked.offsetBytes
#print axioms Cells.Marked.envelopeBytes
#print axioms Cells.Marked.byteRange
#print axioms Cells.Marked.byteRoundtrip

namespace Cells.Marked

def checked (idx crc : Bool) (w z : Nat) (table raw : List Nat) :=
  match parse idx crc w z raw with
  | some (roots,cs) =>
      if table.length = 34*cs.length ∧ cs.zipIdx.all (fun (x,i) => metadataOk table x i) then
        some (roots,cs) else none
  | none => none

theorem checkedRoundtrip (idx crc : Bool) (w z : Nat) (roots table : List Nat) (cs : List Item)
    (ok : fits w z roots cs) (length : table.length = 34*cs.length)
    (agree : cs.zipIdx.all (fun (x,i) => metadataOk table x i) = true) :
    checked idx crc w z table (((frame idx crc w z roots cs).map UInt8.ofNat).map UInt8.toNat) =
      some (roots,cs) := by
  unfold checked
  rw [byteRoundtrip idx crc w z roots cs ok]
  exact ite_eq_left ⟨length,agree⟩

theorem accepted (idx crc : Bool) (w z : Nat) (roots table raw : List Nat) (cs : List Item)
    (h : checked idx crc w z table raw = some (roots,cs)) :
    frame idx crc w z roots cs = raw ∧ table.length = 34*cs.length ∧
      ∀ x i, (x,i) ∈ cs.zipIdx → x.2 ≠ [] →
        x.2.length = 34 ∧ x.2 = (table.drop (34*i)).take 34 := by
  unfold checked at h
  split at h
  · rename_i r xs parsed
    split at h
    · rename_i good
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨exactFrame idx crc w z raw r xs parsed,good.1,?_⟩
      intro x i mem
      exact matched table x i (List.all_eq_true.mp good.2 _ mem)
    · contradiction
  · contradiction

end Cells.Marked
#print axioms Cells.Marked.checkedRoundtrip
#print axioms Cells.Marked.accepted

namespace Cells.MarkedCache
open Wide

-- Offsets include the 34 stored bytes of each marked record. Uses count
-- root occurrences and edges in the unmarked graph, with multiplicity.
def entries (w : Nat) (refs : List Nat) (i base : Nat) : List Marked.Item → List Nat
  | [] => []
  | x::xs =>
    let next := base + (Marked.wire w x).length
    Cache.entry next (refs.count i) :: entries w refs (i+1) next xs

def table (w : Nat) (roots : List Nat) (cs : List Marked.Item) :=
  entries w (roots ++ cs.flatMap (fun x => x.1.refs)) 0 0 cs

theorem fields (w i base : Nat) (refs : List Nat) (x : Marked.Item) (xs : List Marked.Item) :
    let first := (entries w refs i base (x::xs)).headD 0
    first / 2 = base + (Marked.wire w x).length ∧ (first % 2 = 1 ↔ refs.count i > 1) :=
  Cache.entryFields _ _

theorem entriesLength (w i base : Nat) (refs : List Nat) (cs : List Marked.Item) :
    (entries w refs i base cs).length = cs.length := by
  induction cs generalizing i base with
  | nil => rfl
  | cons c cs ih => simp [entries,ih]

theorem indexLength (w z : Nat) (roots : List Nat) (cs : List Marked.Item) :
    (many z (table w roots cs)).length = cs.length*z := by
  have h : ∀ xs : List Nat, (many z xs).length = xs.length*z := by
    intro xs
    induction xs with
    | nil => simp [many]
    | cons x xs ih => simp [many,Frame.emitLength] at *; simp [ih,Nat.add_mul,Nat.add_comm]
  rw [h,table,entriesLength]

def frame (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Marked.Item) :=
  let body := cs.flatMap (Marked.wire w)
  let index := many z (table w roots cs)
  let raw := [181,238,156,114,Frame.flag true crc w + 32,z] ++ (emit w cs.length ++
    (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
      (many w roots ++ (index ++ body))))))
  if crc then raw ++ Frame.checksum raw else raw

def checked (crc : Bool) (w z : Nat) (obs raw : List Nat) := do
  let (roots,cs) ← Marked.candidate true w z raw
  if (table w roots cs).all (· < 256^z) && frame crc w z roots cs == raw &&
      obs.length == 34*cs.length && cs.zipIdx.all (fun (x,i) => Marked.metadataOk obs x i)
    then some (roots,cs) else none

theorem readBody (w z : Nat) (roots : List Nat) (cs : List Marked.Item)
    (flags : Nat) (tail : List Nat) (ok : Marked.fits w z roots cs) :
    let body := cs.flatMap (Marked.wire w)
    let idx := many z (table w roots cs)
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++ (emit w roots.length ++
      (emit w 0 ++ (emit z body.length ++ (many w roots ++ (idx ++ (body ++ tail)))))))
    Marked.candidate true w z raw = some (roots,cs) := by
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have zero : 0 < 256^w := by omega
  have a := manySize w roots p
  have b := Marked.minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (Marked.wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  simp [-List.length_flatMap,-List.append_assoc,Marked.candidate,word _ _ n,
    word _ _ r,word _ _ zero,word _ _ size,sequence w roots _ rf,
    Marked.records w cs tail cf,h2,← indexLength w z roots cs,drop]
  all_goals omega

theorem roundtrip (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Marked.Item)
    (ok : Marked.fits w z roots cs) (bound : ∀ x ∈ table w roots cs, x < 256^z)
    (obs : List Nat) (size : obs.length = 34*cs.length)
    (agree : cs.zipIdx.all (fun (x,i) => Marked.metadataOk obs x i) = true) :
    checked crc w z obs (frame crc w z roots cs) = some (roots,cs) := by
  have h : Marked.candidate true w z (frame crc w z roots cs) = some (roots,cs) := by
    let body := cs.flatMap (Marked.wire w)
    let idx := many z (table w roots cs)
    let tagged := [181,238,156,114,Frame.flag true true w + 32,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (idx ++ body))))))
    cases crc
    · simpa only [frame,Bool.false_eq_true,ite_false,List.append_nil] using
        readBody w z roots cs (Frame.flag true false w + 32) [] ok
    · simpa only [frame,ite_true,List.append_assoc] using
        readBody w z roots cs (Frame.flag true true w + 32) (Frame.checksum tagged) ok
  simp [checked,h,size,agree]
  exact bound

theorem byteRange (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Marked.Item)
    (ok : Marked.fits w z roots cs) : ∀ b ∈ frame crc w z roots cs, b < 256 := by
  have hw := ok.2.1
  have hf : Frame.flag true crc w + 32 < 256 := by cases crc <;> simp [Frame.flag] <;> omega
  exact Marked.envelopeBytes crc w z roots cs ok _ _ hf (manyBytes _ _)

theorem byteRoundtrip (crc : Bool) (w z : Nat) (roots : List Nat) (cs : List Marked.Item)
    (ok : Marked.fits w z roots cs) (bound : ∀ x ∈ table w roots cs, x < 256^z)
    (obs : List Nat) (size : obs.length = 34*cs.length)
    (agree : cs.zipIdx.all (fun (x,i) => Marked.metadataOk obs x i) = true) :
    checked crc w z obs (((frame crc w z roots cs).map UInt8.ofNat).map UInt8.toNat) =
      some (roots,cs) := by
  rw [List.map_map]
  have h : (frame crc w z roots cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (frame crc w z roots cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange crc w z roots cs ok b hb)]
  rw [h,List.map_id]
  exact roundtrip crc w z roots cs ok bound obs size agree


theorem accepted (crc : Bool) (w z : Nat) (roots obs raw : List Nat) (cs : List Marked.Item)
    (ok : checked crc w z obs raw = some (roots,cs)) :
    frame crc w z roots cs = raw ∧ (∀ x ∈ table w roots cs, x < 256^z) ∧
      obs.length = 34*cs.length ∧ ∀ x i, (x,i) ∈ cs.zipIdx → x.2 ≠ [] →
        x.2.length = 34 ∧ x.2 = (obs.drop (34*i)).take 34 := by
  unfold checked at ok
  cases h : Marked.candidate true w z raw with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨rs,ds⟩ := pair
    simp [h] at ok
    obtain ⟨⟨⟨⟨bound,eq⟩,size⟩,agree⟩,rfl,rfl⟩ := ok
    refine ⟨eq,bound,size,?_⟩
    intro x i mem
    exact Marked.matched obs x i (agree x.1 x.2 i mem)

end Cells.MarkedCache
#print axioms Cells.MarkedCache.fields
#print axioms Cells.MarkedCache.entriesLength
#print axioms Cells.MarkedCache.indexLength
#print axioms Cells.MarkedCache.readBody
#print axioms Cells.MarkedCache.roundtrip
#print axioms Cells.MarkedCache.byteRange
#print axioms Cells.MarkedCache.byteRoundtrip
#print axioms Cells.MarkedCache.accepted

namespace Cells.MarkedLegacy
open Marked
open Wide (emit word takeMany bytes)
open Frame (checksum emitLength)

-- Both legacy magics imply a single root and byte offsets without cache bits.
def header (crc : Bool) (high w z : Nat) (cs : List Item) :=
  Legacy.tag crc ++ [high*8+w,z] ++ (emit w cs.length ++ (emit w 1 ++
    (emit w 0 ++ emit z (cs.flatMap (wire w)).length)))

def payload (w z : Nat) (cs : List Item) :=
  offsets w z 0 cs ++ cs.flatMap (wire w)

def frame (crc : Bool) (high w z : Nat) (cs : List Item) :=
  let data := header crc high w z cs ++ payload w z cs
  if crc then data ++ checksum data else data

theorem insertRoot (crc : Bool) (high w z : Nat) (cs : List Item) (tail : List Nat) :
    Legacy.expand w z (header crc high w z cs ++ tail) =
      header crc high w z cs ++ (emit w 0 ++ tail) := by
  have h : (header crc high w z cs).length = 6+3*w+z := by
    cases crc <;> simp [header,Legacy.tag,emitLength] <;> omega
  simp [Legacy.expand,← h]

theorem readBody (crc : Bool) (high w z : Nat) (cs : List Item)
    (tail : List Nat) (ok : fits w z [0] cs) :
    candidate true w z (Legacy.expand w z (header crc high w z cs ++ (payload w z cs ++ tail))) =
      some ([0],cs) := by
  rw [insertRoot]
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have one : 1 < 256^w := r
  have zero : 0 < 256^w := by omega
  have b := minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  have count := emitLength w 0
  cases crc <;> simp [-List.length_flatMap,header,Legacy.tag,payload,List.append_assoc] <;>
    simp [-List.length_flatMap,-List.append_assoc,candidate,word _ _ n,
      word _ _ one,word _ _ zero,word _ _ size,takeMany,Marked.records w cs tail cf,h2,
      ← indexLength w z 0 cs,drop]
  all_goals intro h; rw [h] at count; simp at count; omega

def parse (crc : Bool) (high w z : Nat) (raw : List Nat) := do
  let (rs,cs) ← candidate true w z (Legacy.expand w z raw)
  if rs == [0] && frame crc high w z cs == raw then some (rs,cs) else none

theorem roundtrip (crc : Bool) (high w z : Nat) (cs : List Item)
    (ok : fits w z [0] cs) :
    parse crc high w z (frame crc high w z cs) = some ([0],cs) := by
  have h : candidate true w z (Legacy.expand w z (frame crc high w z cs)) = some ([0],cs) := by
    cases crc
    · simpa [frame] using readBody false high w z cs [] ok
    · simpa [frame,List.append_assoc] using readBody true high w z cs
        (checksum (header true high w z cs ++ payload w z cs)) ok
  simp [parse,h]

theorem byteRange (crc : Bool) (high w z : Nat) (cs : List Item)
    (bits : high < 32) (ok : fits w z [0] cs) :
    ∀ b ∈ frame crc high w z cs, b < 256 := by
  have hw := ok.2.1
  have hz := ok.2.2.2.1
  have h : ∀ b ∈ header crc high w z cs ++ payload w z cs, b < 256 := by
    intro b hb
    simp only [header,payload,List.mem_append] at hb
    rcases hb with ((h|h)|h|h|h|h)|(h|h)
    · cases crc <;> simp [Legacy.tag] at h <;> omega
    · simp at h; omega
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact bytes _ _ _ h
    · exact offsetBytes _ _ _ _ _ h
    · apply Marked.byteRange false false w z [0] cs ok
      simp only [Marked.frame,Bool.false_eq_true,ite_false,List.mem_append]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  intro b hb
  unfold frame at hb
  dsimp only at hb
  split at hb
  · rcases List.mem_append.mp hb with left|right
    · exact h _ left
    · exact bytes _ _ _ (List.mem_reverse.mp right)
  · exact h _ hb

theorem byteRoundtrip (crc : Bool) (high w z : Nat) (cs : List Item)
    (bits : high < 32) (ok : fits w z [0] cs) :
    parse crc high w z (((frame crc high w z cs).map UInt8.ofNat).map UInt8.toNat) =
      some ([0],cs) := by
  rw [List.map_map]
  have h : (frame crc high w z cs).map (UInt8.toNat ∘ UInt8.ofNat) =
      (frame crc high w z cs).map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (byteRange crc high w z cs bits ok b hb)]
  rw [h,List.map_id]
  exact roundtrip crc high w z cs ok

theorem exactFrame (crc : Bool) (high w z : Nat) (raw roots : List Nat) (cs : List Item)
    (ok : parse crc high w z raw = some (roots,cs)) :
    roots = [0] ∧ frame crc high w z cs = raw := by
  unfold parse at ok
  cases h : candidate true w z (Legacy.expand w z raw) with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨rs,ds⟩ := pair
    simp [h] at ok
    obtain ⟨p,rfl,rfl⟩ := ok
    exact p

def checked (crc : Bool) (high w z : Nat) (table raw : List Nat) :=
  match parse crc high w z raw with
  | some (roots,cs) =>
      if table.length = 34*cs.length ∧ cs.zipIdx.all (fun (x,i) => metadataOk table x i) then
        some (roots,cs) else none
  | none => none

theorem checkedRoundtrip (crc : Bool) (high w z : Nat) (table : List Nat) (cs : List Item)
    (bits : high < 32) (ok : fits w z [0] cs) (length : table.length = 34*cs.length)
    (agree : cs.zipIdx.all (fun (x,i) => metadataOk table x i) = true) :
    checked crc high w z table (((frame crc high w z cs).map UInt8.ofNat).map UInt8.toNat) =
      some ([0],cs) := by
  unfold checked
  rw [byteRoundtrip crc high w z cs bits ok]
  exact ite_eq_left ⟨length,agree⟩

theorem accepted (crc : Bool) (high w z : Nat) (roots table raw : List Nat) (cs : List Item)
    (h : checked crc high w z table raw = some (roots,cs)) :
    roots = [0] ∧ frame crc high w z cs = raw ∧ table.length = 34*cs.length ∧
      ∀ x i, (x,i) ∈ cs.zipIdx → x.2 ≠ [] →
        x.2.length = 34 ∧ x.2 = (table.drop (34*i)).take 34 := by
  unfold checked at h
  split at h
  · rename_i r xs parsed
    split at h
    · rename_i good
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨root,eq⟩ := exactFrame crc high w z raw r xs parsed
      refine ⟨root,eq,good.1,?_⟩
      intro x i mem
      exact matched table x i (List.all_eq_true.mp good.2 _ mem)
    · contradiction
  · contradiction

end Cells.MarkedLegacy
#print axioms Cells.MarkedLegacy.insertRoot
#print axioms Cells.MarkedLegacy.readBody
#print axioms Cells.MarkedLegacy.roundtrip
#print axioms Cells.MarkedLegacy.byteRange
#print axioms Cells.MarkedLegacy.byteRoundtrip
#print axioms Cells.MarkedLegacy.exactFrame
#print axioms Cells.MarkedLegacy.checkedRoundtrip
#print axioms Cells.MarkedLegacy.accepted

namespace Cells.Order

-- One depth-one graph with two distinct parents and at most two reachable leaves.
-- "last" is the highest zero-based slot within the layer.
def reverseSlot (first last value : Nat) := if first = value then last else 0

def layer (first other : Nat) (pair : Bool) (f : Nat → Record) :=
  if pair then [f other, f first] else [f first]

theorem lookup (first other i : Nat) (pair : Bool) (f : Nat → Record)
    (mem : i = first ∨ (pair = true ∧ i = other)) :
    (layer first other pair f)[reverseSlot first pair.toNat i]? = some (f i) := by
  rcases mem with rfl | ⟨rfl,rfl⟩
  · cases pair <;> simp [layer,reverseSlot]
  · by_cases eq : first = i <;> simp [layer,reverseSlot,eq]

def link (leaf : Nat) (both : Bool) (i : Nat) :=
  2 + reverseSlot leaf both.toNat i

def parent (leaf : Nat) (both : Bool) (c : Record) : Record :=
  {c with refs := c.refs.map (link leaf both)}

def cells (p leaf : Nat) (both : Bool) (f : Nat → Record) :=
  layer p (1-p) true (fun i => parent leaf both (f i)) ++ layer leaf (5-leaf) both f

theorem parentLookup (p leaf i : Nat) (both : Bool) (f : Nat → Record)
    (hp : p ≤ 1) (hi : i ≤ 1) :
    (cells p leaf both f)[reverseSlot p 1 i]? = some (parent leaf both (f i)) := by
  have h : i = p ∨ (true = true ∧ i = 1-p) := by simp; omega
  unfold cells
  rw [List.getElem?_append_left (by simp [layer,reverseSlot]; split <;> decide)]
  exact lookup p (1-p) i true _ h

theorem leafLookup (p leaf i : Nat) (both : Bool) (f : Nat → Record)
    (mem : i = leaf ∨ (both = true ∧ i = 5-leaf)) :
    (cells p leaf both f)[link leaf both i]? = some (f i) := by
  unfold cells link
  rw [List.getElem?_append_right (by simp [layer])]
  simpa [layer] using lookup leaf (5-leaf) i both f mem

def different (leaf : Nat) (edges : List Nat) :=
  edges.any (fun i => i != leaf)

theorem discovered (leaf i : Nat) (edges : List Nat) (mem : i ∈ edges)
    (h : 2 ≤ leaf ∧ leaf ≤ 3) (valid : ∀ x ∈ edges, 2 ≤ x ∧ x ≤ 3) :
    i = leaf ∨ (different leaf edges = true ∧ i = 5-leaf) := by
  by_cases eq : i = leaf
  · exact .inl eq
  · have := valid i mem
    exact .inr ⟨List.any_eq_true.mpr ⟨i,mem,by simp [eq]⟩,by omega⟩

theorem remaining (leaf : Nat) (edges : List Nat) :
    different leaf edges = false ↔ ∀ i ∈ edges, i = leaf := by
  simp [different]

-- Reference order and multiplicity are observable even when the parents share a child.
theorem children (p leaf : Nat) (edges : List Nat) (f : Nat → Record) (c : Record)
    (h : 2 ≤ leaf ∧ leaf ≤ 3) (valid : ∀ x ∈ edges, 2 ≤ x ∧ x ≤ 3)
    (mem : ∀ x ∈ c.refs, x ∈ edges) :
    let both := different leaf edges
    (parent leaf both c).refs.map (fun i => (cells p leaf both f)[i]?) =
      c.refs.map (fun i => some (f i)) := by
  simp only [parent,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact leafLookup p leaf i _ f (discovered leaf i edges (mem i hi) h valid)

theorem rootOrder (p leaf : Nat) (roots : List Nat) (both : Bool) (f : Nat → Record)
    (hp : p ≤ 1) (valid : ∀ i ∈ roots, i ≤ 1) :
    (roots.map (reverseSlot p 1)).map (fun i => (cells p leaf both f)[i]?) =
      roots.map (fun i => some (parent leaf both (f i))) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact parentLookup p leaf i both f hp (valid i hi)

theorem sameTarget (leaf i j : Nat) (both : Bool)
    (hi : i = leaf ∨ (both = true ∧ i = 5-leaf))
    (hj : j = leaf ∨ (both = true ∧ j = 5-leaf)) :
    link leaf both i = link leaf both j ↔ i = j := by
  unfold link reverseSlot
  cases both <;> simp at * <;> grind

def reorder (roots : List Nat) (cs : List Record) : Option (List Nat × List Record) := do
  let p :: q :: tail := roots | none
  guard (p ≤ 1 && q == 1-p && (tail.isEmpty || tail == [p]))
  guard (cs.length == 3 || cs.length == 4)
  let f : Nat → Record := fun i => cs[i]?.getD ⟨false,false,[],[]⟩
  for (c,i) in cs.zipIdx do
    guard (!c.odd && !c.special && c.payload.length == 1)
    let low := if i < 2 then 65 else 67
    guard (c.payload[0]! == low || c.payload[0]! == low+1)
    if i%2 == 1 then guard (c.payload != (f (i-1)).payload)
    if i < 2 then
      guard (!c.refs.isEmpty && c.refs.length ≤ 4)
      guard (c.refs.all (fun j => 2 ≤ j && j < cs.length))
    else guard c.refs.isEmpty
  -- Both roots occur. Reverse discovery puts the first at slot one.
  -- The reverse scan of its reference list discovers the last edge first.
  let some leaf := (f p).refs.getLast? | none
  let both := different leaf ((f p).refs ++ (f q).refs)
  return (roots.map (reverseSlot p 1), cells p leaf both f)

def canonical (raw : List Nat) : Option (List Nat) := do
  guard (raw.take 6 == [181,238,156,114,1,1])
  let (rs,cs) ← Wide.unpack raw
  let (roots,out) ← reorder rs cs
  return Wide.pack 1 1 roots out

theorem serialized (rs roots : List Nat) (cs out : List Record)
    (valid : Wide.fits 1 1 rs cs) (ok : reorder rs cs = some (roots,out)) :
    canonical (Wide.pack 1 1 rs cs) = some (Wide.pack 1 1 roots out) := by
  have head : (Wide.pack 1 1 rs cs).take 6 = [181,238,156,114,1,1] := by rfl
  simp [canonical,head,Wide.roundtrip 1 1 rs cs valid,ok,guard]

end Cells.Order
#print axioms Cells.Order.lookup
#print axioms Cells.Order.parentLookup
#print axioms Cells.Order.leafLookup
#print axioms Cells.Order.discovered
#print axioms Cells.Order.remaining
#print axioms Cells.Order.children
#print axioms Cells.Order.rootOrder
#print axioms Cells.Order.sameTarget
#print axioms Cells.Order.serialized

namespace Cells.Sharing

-- Content is a branch label, a leaf label and an optional second leaf.
-- Labels are bits. A second label k is encoded by k+1, absence by zero.
abbrev Branch := Nat × Nat × Nat
def valid (b : Branch) := b.1 ≤ 1 ∧ b.2.1 ≤ 1 ∧ b.2.2 ≤ 2
def key (b : Branch) := b.1*6 + b.2.1*3 + b.2.2
def children (b : Branch) :=
  if b.2.2 = 0 then [b.2.1] else [b.2.1,b.2.2-1]

theorem fields (b : Branch) (h : valid b) :
    key b < 12 ∧ (key b / 6,key b / 3 % 2,key b % 3) = b := by
  obtain ⟨x,y,z⟩ := b
  simp [valid,key] at *
  omega

theorem keyEq (a b : Branch) (ha : valid a) (hb : valid b) :
    key a = key b ↔ a = b := by
  constructor
  · intro eq
    have h := (fields a ha).2
    rw [eq,(fields b hb).2] at h
    exact h.symm
  · rintro rfl; rfl

theorem content (a b : Branch) :
    a = b ↔ a.1 = b.1 ∧ children a = children b := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,v,w⟩ := b
  simp [children]
  split <;> split <;> simp <;> omega

-- Put a newly discovered record at the front. Already allocated records
-- keep their relative order when a second reference reaches them.
variable {α : Type} [BEq α] [LawfulBEq α]

def insertFresh (acc : List α) (x : α) :=
  if acc.contains x then acc else x::acc

def slots (xs : List α) := xs.foldl insertFresh []

theorem members (xs acc : List α) (x : α) :
    x ∈ xs.foldl insertFresh acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp [insertFresh]
    split <;> grind

theorem distinct (xs acc : List α) (h : acc.Nodup) :
    (xs.foldl insertFresh acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    simp [insertFresh]
    split <;> simp_all

theorem unique (xs : List α) : (slots xs).Nodup := distinct xs [] (by simp)

theorem reachable (x : α) (xs : List α) : x ∈ slots xs ↔ x ∈ xs := by
  simp [slots,members]

theorem lookup (x : α) (xs : List α) (mem : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  have h := List.idxOf_lt_length_iff.mpr mem
  rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]

theorem sameSlot (a b : α) (xs : List α) (ha : a ∈ xs) (hb : b ∈ xs) :
    xs.idxOf a = xs.idxOf b ↔ a = b := by
  constructor
  · intro eq
    have h := lookup a xs ha
    rw [eq,lookup b xs hb] at h
    exact (Option.some.inj h).symm
  · rintro rfl; rfl

def branches (xs : List Branch) := slots xs.reverse
def leaves (xs : List Branch) :=
  slots ((branches xs).reverse.flatMap (fun b => (children b).reverse))

theorem branchMem (xs : List Branch) (b : Branch) : b ∈ branches xs ↔ b ∈ xs := by
  simp [branches,reachable]

theorem leafMem (xs : List Branch) (x : Nat) :
    x ∈ leaves xs ↔ ∃ b ∈ xs, x ∈ children b := by
  simp only [leaves,reachable,List.mem_flatMap,List.mem_reverse,branchMem]

def parent (xs : List Branch) (b : Branch) : Record :=
  ⟨false,false,[65+b.1],(children b).map (fun x => (leaves xs).idxOf x + (branches xs).length + 1)⟩

def leaf (x : Nat) : Record := ⟨false,false,[67+x],[]⟩

def root (xs : List Branch) : Record :=
  ⟨false,false,[82],xs.map (fun b => (branches xs).idxOf b + 1)⟩

def graph (xs : List Branch) :=
  root xs :: ((branches xs).map (parent xs) ++ (leaves xs).map leaf)

theorem branchOrder (xs : List Branch) :
    (root xs).refs.map (fun i => (graph xs)[i]?) =
      xs.map (fun b => some (parent xs b)) := by
  simp only [root,List.map_map]
  apply List.map_congr_left
  intro b hb
  have h := (branchMem xs b).mpr hb
  simp only [Function.comp_apply,graph,List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using List.idxOf_lt_length_iff.mpr h),
    List.getElem?_map,lookup b _ h]
  rfl

theorem childOrder (xs : List Branch) (b : Branch) (hb : b ∈ xs) :
    (parent xs b).refs.map (fun i => (graph xs)[i]?) =
      (children b).map (fun x => some (leaf x)) := by
  simp only [parent,List.map_map]
  apply List.map_congr_left
  intro x hx
  have h := (leafMem xs x).mpr ⟨b,hb,hx⟩
  simp only [Function.comp_apply,graph,List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel,
    List.getElem?_map,lookup x _ h]
  rfl

theorem merged (xs : List Branch) (a b : Branch) (ha : a ∈ xs) (hb : b ∈ xs) :
    (branches xs).idxOf a + 1 = (branches xs).idxOf b + 1 ↔
    a.1 = b.1 ∧ children a = children b := by
  rw [Nat.add_right_cancel_iff,sameSlot a b _ ((branchMem _ _).mpr ha) ((branchMem _ _).mpr hb),
    content]

def readBranch (cs : List Record) (start i : Nat) : Option Branch := do
  let c ← cs[i]?
  let [label] := c.payload | none
  guard (65 ≤ label && label ≤ 66)
  let labels ← c.refs.mapM fun j => do
    guard (start ≤ j)
    let child ← cs[j]?
    let [x] := child.payload | none
    guard (67 ≤ x && x ≤ 68)
    return x-67
  match labels with
  | [x] => return (label-65,x,0)
  | [x,y] => return (label-65,x,y+1)
  | _ => none

def read (cs : List Record) : Option (List Branch) := do
  guard (3 ≤ cs.length && cs.length ≤ 5)
  let c ← cs[0]?
  guard (c.payload == [82] && 2 ≤ c.refs.length && c.refs.length ≤ 4)
  guard (c.refs.contains 1 && c.refs.all (fun i => i == 1 || i == 2))
  let start := if c.refs.contains 2 then 3 else 2
  guard (start < cs.length && cs.length ≤ start+2)
  for (r,i) in cs.zipIdx do
    guard (!r.special && !r.odd)
    if i ≥ start then
      guard (r.refs.isEmpty && (r.payload == [67] || r.payload == [68]))
  c.refs.mapM (readBranch cs start)

def canonical (raw : List Nat) : Option (List Nat) := do
  guard (raw.take 6 == [181,238,156,114,1,1])
  let ([0],cs) ← Wide.unpack raw | none
  let xs ← read cs
  return Wide.pack 1 1 [0] (graph xs)

theorem serialized (cs : List Record) (xs : List Branch)
    (valid : Wide.fits 1 1 [0] cs) (ok : read cs = some xs) :
    canonical (Wide.pack 1 1 [0] cs) = some (Wide.pack 1 1 [0] (graph xs)) := by
  have head : (Wide.pack 1 1 [0] cs).take 6 = [181,238,156,114,1,1] := by rfl
  simp [canonical,head,Wide.roundtrip 1 1 [0] cs valid,ok,guard]

end Cells.Sharing
#print axioms Cells.Sharing.fields
#print axioms Cells.Sharing.keyEq
#print axioms Cells.Sharing.content
#print axioms Cells.Sharing.members
#print axioms Cells.Sharing.distinct
#print axioms Cells.Sharing.unique
#print axioms Cells.Sharing.reachable
#print axioms Cells.Sharing.lookup
#print axioms Cells.Sharing.sameSlot
#print axioms Cells.Sharing.branchMem
#print axioms Cells.Sharing.leafMem
#print axioms Cells.Sharing.branchOrder
#print axioms Cells.Sharing.childOrder
#print axioms Cells.Sharing.merged
#print axioms Cells.Sharing.serialized

namespace Cells.Chains

-- Two unary chains under R. A is allowed one 64-record suffix cut,
-- B fits its initial allowance and contributes no further cuts.
def domain (a b : Nat) : Prop := 2 ≤ a ∧ a ≤ 95 ∧ 2 ≤ b ∧ b ≤ 32

def cut (a b : Nat) := if a < 64 then if a + b < 64 then a - 1 else 0 else a - 64

def budget (a b : Nat) := if a ≤ 31 then a else min a (63 - b)

-- A unary chain of n records below the top tier is clipped to 63,
-- then recalculated using its child's final weight.
def unary : Nat → Nat
  | 0 => 0
  | n + 1 => if unary n + 1 ≤ min (n+1) 63 then unary n + 1 else 0

theorem unaryWeight (n : Nat) (h : n ≤ 95) : unary n = n % 64 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unary,ih (by omega)]
    split <;> omega

theorem topBudget (a b : Nat) (h : domain a b) : budget a b = min a (63-b) := by
  unfold domain at h
  unfold budget
  split <;> omega

theorem cutBound (a b : Nat) (h : domain a b) : cut a b < a := by
  unfold domain at h
  unfold cut
  repeat' first | omega | split

theorem cutWeight (a b : Nat) (h : domain a b) :
    cut a b = (if unary (a-1) + 1 > budget a b then 0
                else if a ≤ 64 then a - 1 else a - 64) := by
  rw [topBudget a b h,unaryWeight (a-1) (by unfold domain at h; omega)]
  unfold domain at h
  unfold cut
  repeat' first | omega | split

def posA (k b i : Nat) := if i = 0 then 1 else if i ≤ k then 2+i else 1+b+i
def posB (k i : Nat) := if i = 0 then 2 else 2+k+i

def item (label count i next : Nat) : Record :=
  ⟨false,false,[label],if i+1 < count then [next] else []⟩

def atSlot (a b k j : Nat) : Record :=
  if j = 0 then ⟨false,false,[82],[1,2]⟩
  else if j = 1 then item 65 a 0 (posA k b 1)
  else if j = 2 then item 66 b 0 (posB k 1)
  else if j ≤ 2+k then item 65 a (j-2) (posA k b (j-2+1))
  else if j ≤ 1+k+b then item 66 b (j-2-k) (posB k (j-2-k+1))
  else item 65 a (j-1-b) (posA k b (j-1-b+1))

def graph (a b k : Nat) := (List.range (1+a+b)).map (atSlot a b k)

theorem lookup (a b k j : Nat) (h : j < 1+a+b) :
    (graph a b k)[j]? = some (atSlot a b k j) := by
  simp [graph,h]

theorem first (a b k : Nat) :
    (graph a b k)[0]? = some ⟨false,false,[82],[1,2]⟩ := lookup a b k 0 (by omega)

theorem ascendA (k b i : Nat) (h : b ≥ 2) : posA k b i < posA k b (i+1) := by
  unfold posA
  repeat' first | omega | split

theorem ascendB (k i : Nat) : posB k i < posB k (i+1) := by
  unfold posB
  repeat' first | omega | split

theorem apart (k b i j : Nat) (h : j < b) : posA k b i ≠ posB k j := by
  unfold posA posB
  repeat' first | omega | split

theorem left (a b k i : Nat) (h : domain a b) (u : i < a) :
    (graph a b k)[posA k b i]? = some (item 65 a i (posA k b (i+1))) := by
  unfold domain at h
  rw [lookup a b k _ (by unfold posA; repeat' first | omega | split)]
  unfold atSlot
  by_cases z : i = 0
  · subst i; rfl
  by_cases s : i ≤ k
  · rw [show posA k b i = 2+i by simp [posA,z,s]]
    simp [z,show 2+i ≠ 1 by omega,show 2+i ≤ 2+k by omega]
  · rw [show posA k b i = 1+b+i by simp [posA,z,s]]
    simp [show 1+b+i ≠ 1 by omega,show 1+b+i ≠ 2 by omega,show ¬ 1+b+i ≤ 2+k by omega,
      show ¬ 1+b+i ≤ 1+k+b by omega,show 1+b+i-1-b=i by omega]

theorem right (a b k i : Nat) (h : domain a b) (c : k < a) (u : i < b) :
    (graph a b k)[posB k i]? = some (item 66 b i (posB k (i+1))) := by
  unfold domain at h
  rw [lookup a b k _ (by unfold posB; repeat' first | omega | split)]
  unfold atSlot
  by_cases z : i = 0
  · subst i; rfl
  rw [show posB k i = 2+k+i by simp [posB,z]]
  simp [show 2+k+i ≠ 1 by omega,show 2+k+i ≠ 2 by omega,show ¬ 2+k+i ≤ 2+k by omega,
    show 2+k+i ≤ 1+k+b by omega,show 2+k+i-2-k=i by omega]


def trace (cs : List Record) (label : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i => do
    let r ← cs[i]?
    guard (!r.odd && !r.special && r.payload == [label])
    match r.refs with
    | [] => return 1
    | [j] => guard (i < j); return (← trace cs label fuel j) + 1
    | _ => none

def width (a b : Nat) := if 1+a+b < 65 then 1 else 2

def read (cs : List Record) : Option (Nat × Nat) := do
  guard (cs.length ≤ 128)
  let r ← cs[0]?
  guard (!r.odd && !r.special && r.payload == [82])
  let [x,y] := r.refs | none
  let a ← trace cs 65 95 x
  let b ← trace cs 66 32 y
  guard (a ≥ 2 && b ≥ 2 && 1+a+b == cs.length)
  return (a,b)

def canonical (raw : List Nat) : Option (List Nat) := do
  let ([0],cs) ← Wide.unpack raw | none
  let (a,b) ← read cs
  guard (raw.take 6 == [181,238,156,114,1,width a b])
  return Wide.pack 1 (width a b) [0] (graph a b (cut a b))

theorem serialized (cs : List Record) (a b : Nat)
    (valid : Wide.fits 1 (width a b) [0] cs) (ok : read cs = some (a,b)) :
    canonical (Wide.pack 1 (width a b) [0] cs) =
      some (Wide.pack 1 (width a b) [0] (graph a b (cut a b))) := by
  have head : (Wide.pack 1 (width a b) [0] cs).take 6 = [181,238,156,114,1,width a b] := by rfl
  simp [canonical,head,Wide.roundtrip 1 (width a b) [0] cs valid,ok,guard]

-- Executable level-zero representations. Digest computation itself is a parameter.
abbrev Hash := List Nat → List Nat
def chainHash (hash : Hash) (label : Nat) : Nat → List Nat
  | 0 => hash [0,2,label]
  | n+1 => hash ([1,2,label,0,n] ++ chainHash hash label n)

def fromGraph (hash : Hash) (cs : List Record) : Nat → Nat → Option (List Nat)
  | 0, i => do
    let r ← cs[i]?
    guard r.refs.isEmpty
    return hash r.wire
  | n+1, i => do
    let r ← cs[i]?
    let [j] := r.refs | none
    let digest ← fromGraph hash cs n j
    return hash (r.wire.dropLast ++ [0,n] ++ digest)

theorem chainResult (hash : Hash) (cs : List Record) (label count : Nat)
    (pos : Nat → Nat)
    (h : ∀ j, j < count → cs[pos j]? = some (item label count j (pos (j+1))))
    (n i : Nat) (len : i+n+1 = count) :
    fromGraph hash cs n (pos i) = some (chainHash hash label n) := by
  induction n generalizing i with
  | zero =>
    rw [fromGraph,h i (by omega)]
    simp [item,show ¬ i+1 < count by omega,guard,chainHash,Record.wire]
  | succ n ih =>
    rw [fromGraph,h i (by omega)]
    simp [item,show i+1 < count by omega,ih (i+1) (by omega),chainHash,Record.wire]


theorem traced (hash : Hash) (cs : List Record) (label fuel i n : Nat)
    (h : trace cs label fuel i = some n) :
    0 < n ∧ n ≤ fuel ∧ fromGraph hash cs (n-1) i = some (chainHash hash label (n-1)) := by
  induction fuel generalizing i n with
  | zero => simp [trace] at h
  | succ fuel ih =>
    cases e : cs[i]? with
    | none => simp [trace,e] at h
    | some r =>
      obtain ⟨s,o,p,refs⟩ := r
      have valid : s = false ∧ o = false ∧ p = [label] := by
        apply Classical.byContradiction
        intro bad
        simp [trace,e,guard] at h
        split at h
        · grind
        · contradiction
      obtain ⟨rfl,rfl,rfl⟩ := valid
      match refs with
      | [] =>
        simp [trace,e,guard] at h
        subst n
        simp [fromGraph,e,chainHash,Record.wire,guard]
      | [j] =>
        cases t : trace cs label fuel j with
        | none => simp [trace,e,guard,t] at h
        | some m =>
          have hn : n = m+1 := by
            simp [trace,e,guard,t] at h
            split at h
            · simp_all
            · contradiction
          obtain ⟨hp,hl,he⟩ := ih j m t
          subst n
          cases m with
          | zero => omega
          | succ m =>
            simp [fromGraph,e,chainHash,Record.wire,show fromGraph hash cs m j =
              some (chainHash hash label m) from he]
            omega
      | _::_::_ => simp [trace,e,guard] at h

def rootHash (hash : Hash) (cs : List Record) (a b : Nat) : Option (List Nat) := do
  let r ← cs[0]?
  let [x,y] := r.refs | none
  let leftHash ← fromGraph hash cs (a-1) x
  let rightHash ← fromGraph hash cs (b-1) y
  return hash (r.wire.take 3 ++ [0,a-1,0,b-1] ++ leftHash ++ rightHash)

def result (hash : Hash) (a b : Nat) :=
  hash ([2,2,82,0,a-1,0,b-1] ++ chainHash hash 65 (a-1) ++ chainHash hash 66 (b-1))

theorem outputRoot (hash : Hash) (a b : Nat) (h : domain a b) :
    rootHash hash (graph a b (cut a b)) a b = some (result hash a b) := by
  let k := cut a b
  have ha : fromGraph hash (graph a b k) (a-1) 1 = some (chainHash hash 65 (a-1)) :=
    chainResult hash _ 65 a (posA k b) (left a b k · h) (a-1) 0 (by unfold domain at h; omega)
  have hb : fromGraph hash (graph a b k) (b-1) 2 = some (chainHash hash 66 (b-1)) :=
    chainResult hash _ 66 b (posB k) (fun i => right a b k i h (cutBound a b h))
      (b-1) 0 (by unfold domain at h; omega)
  simp [rootHash,first,ha,hb,result,Record.wire,k] at *

theorem inputRoot (hash : Hash) (cs : List Record) (a b : Nat) (h : read cs = some (a,b)) :
    domain a b ∧ rootHash hash cs a b = some (result hash a b) := by
  unfold read at h
  simp only [bind,Option.bind_eq_some_iff] at h

  obtain ⟨_,_,⟨s,o,p,rs⟩,hr,_,hv,ht⟩ := h
  simp [guard] at hv
  obtain ⟨rfl,rfl,rfl⟩ := hv
  split at ht
  · rename_i x y e
    simp only [Option.bind_eq_some_iff] at ht
    obtain ⟨u,hu,w,hw,_,hg,eq⟩ := ht
    change some (u,w) = some (a,b) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    have ha := traced hash cs 65 95 x u hu
    have hb := traced hash cs 66 32 y w hw
    constructor
    · simp [guard] at hg
      unfold domain
      omega
    · simp [rootHash,hr,show rs = [x,y] from e,ha.2.2,hb.2.2,result,Record.wire]
  · contradiction

theorem rootPreserved (hash : Hash) (cs : List Record) (a b : Nat) (h : read cs = some (a,b)) :
    rootHash hash cs a b = rootHash hash (graph a b (cut a b)) a b := by
  have t := inputRoot hash cs a b h
  rw [t.2,outputRoot hash a b t.1]

end Cells.Chains
#print axioms Cells.Chains.unaryWeight
#print axioms Cells.Chains.topBudget
#print axioms Cells.Chains.cutBound
#print axioms Cells.Chains.cutWeight
#print axioms Cells.Chains.lookup
#print axioms Cells.Chains.first
#print axioms Cells.Chains.ascendA
#print axioms Cells.Chains.ascendB
#print axioms Cells.Chains.apart
#print axioms Cells.Chains.left
#print axioms Cells.Chains.right
#print axioms Cells.Chains.serialized
#print axioms Cells.Chains.chainResult
#print axioms Cells.Chains.traced
#print axioms Cells.Chains.outputRoot
#print axioms Cells.Chains.inputRoot
#print axioms Cells.Chains.rootPreserved

namespace Cells.Chains

theorem follow (cs : List Record) (label count : Nat)
    (pos : Nat → Nat)
    (h : ∀ j, j < count → cs[pos j]? = some (item label count j (pos (j+1))))
    (inc : ∀ j, pos j < pos (j+1))
    (fuel i : Nat) (len : count ≤ i + fuel) (lt : i < count) :
    trace cs label fuel (pos i) = some (count-i) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [trace,h i lt]
    by_cases z : i+1 < count
    · simp [item,z,guard,inc i,ih (i+1) (by omega) z]
      omega
    · simp [item,z,guard]
      omega

theorem graphAccepted (a b : Nat) (h : domain a b) :
    read (graph a b (cut a b)) = some (a,b) := by
  let k := cut a b
  obtain ⟨u,v,x,y⟩ := h
  have d : domain a b := ⟨u,v,x,y⟩
  have ha : trace (graph a b k) 65 95 1 = some a :=
    follow _ 65 a (posA k b) (left a b k · d) (fun i => ascendA k b i x) 95 0 v (by omega)
  have hb : trace (graph a b k) 66 32 2 = some b :=
    follow _ 66 b (posB k) (fun i => right a b k i d (cutBound a b d)) (ascendB k) 32 0 y (by omega)
  have l : (graph a b (cut a b)).length = 1+a+b := by simp [graph]
  have small : 1+a+b ≤ 128 := by omega
  simp [read,first,ha,hb,l,small,u,x,guard,k] at *

theorem perSlot (a b k j : Nat) (h : domain a b) (c : k < a) (u : j < 1+a+b) :
  let r := atSlot a b k j
  Wide.valid 1 r ∧
  (Wide.wire 1 r).length + (if j = posA k b (a-1) then 1 else 0) +
    (if j = posB k (b-1) then 1 else 0) = 4 + (if j = 0 then 1 else 0) := by
  unfold domain at h
  simp only [atSlot]
  have s : posB k (b-1) = 2+k+(b-1) := by simp [posB,show b-1≠0 by omega]
  have t : posA k b (a-1) = (if k = a-1 then 2+(a-1) else 1+b+(a-1)) := by
    unfold posA
    repeat' first | omega | split
  rw [s,t]
  repeat' split
  all_goals simp [item,Wide.valid,Record.valid,Wide.wire,Wide.many,Wide.emit,posA,posB]
  all_goals repeat' first | omega | split
  all_goals simp <;> omega

theorem prefixSize (a b k n : Nat) (h : domain a b) (c : k < a) (u : n ≤ 1+a+b) :
    (((List.range n).map (atSlot a b k)).flatMap (Wide.wire 1)).length +
      (if posA k b (a-1) < n then 1 else 0) + (if posB k (b-1) < n then 1 else 0) =
        4*n + (if 0 < n then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := (perSlot a b k n h c (by omega)).2
    have prev := ih (by omega)
    rw [List.range_succ,List.map_append,List.flatMap_append,List.length_append]
    simp only [List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    repeat' first | omega | split at e | split at prev | split

theorem exactSize (a b k : Nat) (h : domain a b) (c : k < a) :
    ((graph a b k).flatMap (Wide.wire 1)).length = 3+4*(a+b) := by
  have t := prefixSize a b k (1+a+b) h c (by omega)
  unfold domain at h
  have ka : posA k b (a-1) < 1+a+b := by unfold posA; repeat' first | omega | split
  have kb : posB k (b-1) < 1+a+b := by unfold posB; repeat' first | omega | split
  rw [ite_eq_left ka,ite_eq_left kb,ite_eq_left (by omega : 0 < 1+a+b)] at t
  unfold graph
  omega

theorem fits (a b k : Nat) (h : domain a b) (c : k < a) :
    Wide.fits 1 (width a b) [0] (graph a b k) := by
  have len : (graph a b k).length = 1+a+b := by simp [graph]
  have valid : ∀ r ∈ graph a b k, Wide.valid 1 r := by
    intro r hr
    simp [graph] at hr
    obtain ⟨j,u,rfl⟩ := hr
    exact (perSlot a b k j h c u).1
  unfold Wide.fits
  rw [exactSize a b k h c,len]
  unfold domain at h
  unfold width
  split <;> simp <;> exact ⟨by omega,by omega,valid⟩

theorem fixed (a b : Nat) (h : domain a b) :
    let wire := Wide.pack 1 (width a b) [0] (graph a b (cut a b))
    canonical wire = some wire :=
  serialized _ a b (fits a b _ h (cutBound a b h)) (graphAccepted a b h)

theorem idempotent (raw out : List Nat) (h : canonical raw = some out) :
    canonical out = some out := by
  unfold canonical at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,m⟩ := h
  split at m
  · simp only [Option.bind_eq_some_iff] at m
    obtain ⟨⟨a,b⟩,hr,_,_,e⟩ := m
    change some (Wide.pack 1 (width a b) [0] (graph a b (cut a b))) = some out at e
    rw [← Option.some.inj e]
    exact fixed a b (inputRoot id _ a b hr).1
  · contradiction

def digest (hash : Hash) (raw : List Nat) : Option (List Nat) := do
  let ([0],cs) ← Wide.unpack raw | none
  let (a,b) ← read cs
  rootHash hash cs a b

theorem wireRoot (hash : Hash) (raw out : List Nat) (h : canonical raw = some out) :
    ∃ root, digest hash raw = some root ∧ digest hash out = some root := by
  unfold canonical at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,hu,m⟩ := h
  split at m
  · rename_i cs
    simp only [Option.bind_eq_some_iff] at m
    obtain ⟨⟨a,b⟩,hr,_,_,e⟩ := m
    change some (Wide.pack 1 (width a b) [0] (graph a b (cut a b))) = some out at e
    have hinput := inputRoot hash cs a b hr
    have hfit := fits a b _ hinput.1 (cutBound a b hinput.1)
    refine ⟨result hash a b,?_,?_⟩
    · simp [digest,hu,hr,hinput.2]
    · rw [← Option.some.inj e]
      simp [digest,Wide.roundtrip 1 (width a b) [0] _ hfit,
        graphAccepted a b hinput.1,outputRoot hash a b hinput.1]
  · contradiction

end Cells.Chains
#print axioms Cells.Chains.follow
#print axioms Cells.Chains.graphAccepted
#print axioms Cells.Chains.perSlot
#print axioms Cells.Chains.prefixSize
#print axioms Cells.Chains.exactSize
#print axioms Cells.Chains.fits
#print axioms Cells.Chains.fixed
#print axioms Cells.Chains.idempotent
#print axioms Cells.Chains.wireRoot

namespace Cells.Roots

abbrev Observation := Nat × List Nat
abbrev Hash := List Nat → List Nat

-- The level-zero representation orders all child depths before all child digests.
def preimage (c : Record) (xs : List Observation) : List Nat :=
  [c.refs.length,2*c.payload.length-c.odd.toNat] ++ c.payload ++
    xs.flatMap (fun x => [x.1/256,x.1%256]) ++ xs.flatMap Prod.snd

def combine (hash : Hash) (c : Record) (xs : List Observation) : Observation :=
  ((xs.map (fun x => x.1 + 1)).foldl max 0,hash (preimage c xs))

-- Fuel bounds the number of visited records on each root-to-leaf path.
def observe (hash : Hash) (cs : List Record) : Nat → Nat → Option Observation
  | 0, _ => none
  | fuel+1, i => do
    let r ← cs[i]?
    guard (!r.special)
    let xs ← r.refs.mapM (observe hash cs fuel)
    return combine hash r xs

theorem mapSame {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (by simp_all)]

theorem mapOk {α β : Type} (xs : List α) (f : α → Option β)
    (h : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := h x (by simp)
    obtain ⟨ys,hys⟩ := ih (by simp_all)
    exact ⟨y::ys,by simp [hy,hys]⟩

-- Dead inputs can disappear and multiple equal records can share a slot.
structure Layout (cs ds : List Record) (live : Nat → Prop) (f rank : Nat → Nat) : Prop where
  step : ∀ i, live i → ∃ c, cs[i]? = some c ∧ c.special = false ∧
    ds[f i]? = some {c with refs := c.refs.map f} ∧
    ∀ j ∈ c.refs, live j ∧ rank j < rank i

variable {cs ds : List Record} {live : Nat → Prop} {f rank : Nat → Nat}

theorem equal (h : Layout cs ds live f rank) (hash : Hash) (fuel i : Nat) (u : live i) :
    observe hash cs fuel i = observe hash ds fuel (f i) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨c,hc,ordinary,target,desc⟩ := h.step i u
    have same := mapSame c.refs (observe hash cs fuel) (observe hash ds fuel ∘ f)
      (fun j hj => ih j (desc j hj).1)
    simp [observe,hc,target,ordinary,guard,same,combine,preimage]

theorem success (h : Layout cs ds live f rank) (hash : Hash) (fuel i : Nat)
    (u : live i) (lt : rank i < fuel) : ∃ x, observe hash cs fuel i = some x := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨c,hc,ordinary,_,desc⟩ := h.step i u
    have ok : ∀ j ∈ c.refs, ∃ x, observe hash cs fuel j = some x := by
      intro j hj
      obtain ⟨l,r⟩ := desc j hj
      exact ih j l (by omega)
    obtain ⟨ys,hys⟩ := mapOk _ _ ok
    exact ⟨combine hash c ys,by simp [observe,hc,ordinary,hys,guard]⟩

theorem roots (h : Layout cs ds live f rank) (hash : Hash) (fuel : Nat) (rs : List Nat)
    (u : ∀ i ∈ rs, live i ∧ rank i < fuel) :
    ∃ ys, rs.mapM (observe hash cs fuel) = some ys ∧
      (rs.map f).mapM (observe hash ds fuel) = some ys := by
  have eq := mapSame rs (observe hash cs fuel) (observe hash ds fuel ∘ f)
    (fun i hi => equal h hash fuel i (u i hi).1)
  obtain ⟨ys,hys⟩ := mapOk rs (observe hash cs fuel)
    (fun i hi => success h hash fuel i (u i hi).1 (u i hi).2)
  exact ⟨ys,hys,by rw [List.mapM_map,←eq,hys]⟩

end Cells.Roots
#print axioms Cells.Roots.mapSame
#print axioms Cells.Roots.mapOk
#print axioms Cells.Roots.equal
#print axioms Cells.Roots.success
#print axioms Cells.Roots.roots

namespace Cells.Order
def atIndex (cs : List Record) (i : Nat) : Record := cs[i]?.getD ⟨false,false,[],[]⟩
def live (edges : List Nat) (i : Nat) := i ≤ 1 ∨ i ∈ edges
def move (p leaf : Nat) (both : Bool) (i : Nat) :=
  if i ≤ 1 then reverseSlot p 1 i else link leaf both i
def rank (i : Nat) := if i ≤ 1 then 1 else 0

theorem layout (p leaf : Nat) (edges : List Nat) (cs : List Record)
    (hp : p ≤ 1) (hl : 2 ≤ leaf ∧ leaf ≤ 3)
    (valid : ∀ j ∈ edges, 2 ≤ j ∧ j ≤ 3)
    (mem : ∀ i, i ≤ 1 → ∀ j ∈ (atIndex cs i).refs, j ∈ edges)
    (good : ∀ i, live edges i → cs[i]? = some (atIndex cs i) ∧
      (atIndex cs i).special = false ∧ (2 ≤ i → (atIndex cs i).refs = [])) :
    let both := different leaf edges
    Roots.Layout cs (cells p leaf both (atIndex cs)) (live edges) (move p leaf both) rank := by
  intro both
  constructor
  intro i hi
  obtain ⟨hc,ok,empty⟩ := good i hi
  refine ⟨_,hc,ok,?_⟩
  by_cases u : i ≤ 1
  · have m : (atIndex cs i).refs.map (move p leaf both) =
        (atIndex cs i).refs.map (link leaf both) := by
      apply List.map_congr_left
      intro j hj
      have := valid j (mem i u j hj)
      simp [move,show ¬ j ≤ 1 by omega]
    constructor
    · rw [m,show move p leaf both i = reverseSlot p 1 i by simp [move,u]]
      exact parentLookup p leaf i both _ hp u
    · intro j hj
      have e := mem i u j hj
      have := valid j e
      exact ⟨Or.inr e,by simp [rank,u,show ¬ j ≤ 1 by omega]⟩
  · have e : i ∈ edges := hi.resolve_left u
    have l := leafLookup p leaf i both (atIndex cs) (discovered leaf i edges e hl valid)
    simp [move,u,empty (by omega),l]
    cases ht : atIndex cs i with
    | mk s o p rs =>
      simp [ht] at empty
      simp [empty (by omega)]

theorem checked {α : Type} {f : α → PUnit → Option (ForInStep PUnit)}
    {xs : List α} {u : PUnit} (ok : forIn xs PUnit.unit f = some u)
    (P : α → Prop) (step : ∀ x s, f x PUnit.unit = some s → s = .yield PUnit.unit ∧ P x) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨s,hs,h⟩ := ok
    obtain ⟨rfl,hx⟩ := step x s hs
    simp [hx]; exact ih h

def short (c : Record) : Prop :=
  c.odd = false ∧ c.payload.length = 1 ∧ c.payload[0]! ≤ 68 ∧ c.refs.length ≤ 4

theorem validSlot (c : Record) (h : short c) (u : ∀ j ∈ c.refs, j < 256) :
    Wide.valid 1 c ∧ (Wide.wire 1 c).length ≤ 7 := by
  obtain ⟨odd,len,byte,refs⟩ := h
  obtain ⟨x,hx⟩ : ∃ x, c.payload = [x] := by
    cases e : c.payload with
    | nil => simp [e] at len
    | cons x xs => simp [e] at len; exact ⟨x,by simp [len]⟩
  simp [hx] at byte
  simp [Wide.valid,Record.valid,Wide.wire,odd,hx,refs,Wide.many,Wide.emit]
  have one : ∀ js : List Nat, (js.map (fun _ => 1)).sum = js.length := by
    intro js
    induction js <;> simp_all [Nat.add_comm]
  exact ⟨⟨by omega,u⟩,by rw [one]; exact refs⟩

theorem body (cs : List Record) (h : ∀ c ∈ cs, (Wide.wire 1 c).length ≤ 7) :
    (cs.flatMap (Wide.wire 1)).length ≤ 7 * cs.length := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp at h
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have := ih h.2
    omega

theorem fitsOrder (p leaf : Nat) (both : Bool) (rs : List Nat) (f : Nat → Record)
    (hp : p ≤ 1) (hr : rs.length ≤ 3)
    (parents : ∀ i, i ≤ 1 → short (f i))
    (leaves : ∀ i, i = leaf ∨ (both = true ∧ i = 5-leaf) → short (f i) ∧ (f i).refs = []) :
    Wide.fits 1 1 (rs.map (reverseSlot p 1)) (cells p leaf both f) := by
  have good : ∀ c ∈ cells p leaf both f, Wide.valid 1 c ∧ (Wide.wire 1 c).length ≤ 7 := by
    intro c hc
    rw [cells] at hc
    rcases List.mem_append.mp hc with h|h
    · have : ∃ i, i ≤ 1 ∧ c = parent leaf both (f i) := by
        simp [layer] at h
        rcases h with rfl|rfl
        · exact ⟨1-p,by omega,rfl⟩
        · exact ⟨p,hp,rfl⟩
      obtain ⟨i,u,rfl⟩ := this
      apply validSlot
      · simpa [short,parent] using parents i u
      · intro j hj
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
        cases both <;> simp [link,reverseSlot] <;> split <;> decide
    · have : short c ∧ c.refs = [] := by
        cases both <;> simp [layer] at * <;> grind
      apply validSlot c this.1
      simp [this.2]
  have bound := body _ (fun c hc => (good c hc).2)
  have count : (cells p leaf both f).length ≤ 4 := by cases both <;> simp [cells,layer]
  refine ⟨by decide,by decide,by decide,by decide,by simp; omega,by simp; omega,
    by simp only [Nat.pow_one]; omega,?_,fun c hc => (good c hc).1⟩
  simp [reverseSlot]
  intro i _
  split <;> decide

theorem orderRoots (hash : Roots.Hash) (rs out : List Nat) (cs ds : List Record)
    (h : reorder rs cs = some (out,ds)) :
    Wide.fits 1 1 out ds ∧ ∃ ys, rs.mapM (Roots.observe hash cs 2) = some ys ∧
      out.mapM (Roots.observe hash ds 2) = some ys := by
  unfold reorder at h
  split at h
  · rename_i p q tail
    simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hp,_,hlen,_,hloop,hres⟩ := h
    simp [guard] at hp hlen
    have ok := checked hloop (fun (c,i) => short c ∧ c.special = false ∧
      (i < 2 → ∀ j ∈ c.refs, 2 ≤ j ∧ j < cs.length) ∧ (2 ≤ i → c.refs = [])) (by
        intro x s e
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨_,h1,_,lab,h2⟩ := e
        simp [guard] at h1 lab
        unfold short
        split at h2
        · obtain ⟨_,_,h2⟩ := Option.bind_eq_some_iff.mp h2
          split at h2 <;> simp [Option.bind_eq_some_iff,guard] at h2 <;> grind
        · split at h2 <;> simp [Option.bind_eq_some_iff,guard] at h2 <;> grind)
    let edges := (atIndex cs p).refs ++ (atIndex cs q).refs
    have mem : ∀ i, i ≤ 1 → ∀ j ∈ (atIndex cs i).refs, j ∈ edges := by
      intro i hi j hj
      have : i = p ∨ i = q := by omega
      rcases this with rfl|rfl <;> simp [edges,hj]
    have get : ∀ i, i < cs.length → cs[i]? = some (atIndex cs i) := by
      intro i bound
      simp [atIndex,List.getElem?_eq_getElem bound]
    have targets : ∀ i, i ≤ 1 → ∀ j ∈ (atIndex cs i).refs, 2 ≤ j ∧ j < cs.length := by
      intro i hi
      exact (ok (_,i) (List.mem_zipIdx_iff_getElem?.mpr (get i (by omega)))).2.2.1 (by omega)
    have valid : ∀ j ∈ edges, 2 ≤ j ∧ j < cs.length := by
      intro j hj
      rcases List.mem_append.mp hj with hj|hj
      · exact targets p hp.1 j hj
      · exact targets q (by omega) j hj
    have good : ∀ i, live edges i → cs[i]? = some (atIndex cs i) ∧
        (atIndex cs i).special = false ∧ (2 ≤ i → (atIndex cs i).refs = []) := by
      intro i hi
      have bound : i < cs.length := by
        rcases hi with hi|hi
        · omega
        · exact (valid i hi).2
      have hi := ok (_,i) (List.mem_zipIdx_iff_getElem?.mpr (get i bound))
      exact ⟨get i bound,hi.2.1,hi.2.2.2⟩
    have rsok : ∀ i ∈ p::q::tail, i ≤ 1 := by
      by_cases e : tail = []
      · simp [e]; omega
      · simp [hp.2.2 e]; omega
    split at hres
    · rename_i leaf el
      have hl := valid leaf (mem p hp.1 leaf (List.mem_of_getLast? el))
      let both := different leaf edges
      change some ((p::q::tail).map (reverseSlot p 1),cells p leaf both (atIndex cs)) = some (out,ds) at hres
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hres)
      have l := layout p leaf edges cs hp.1 (by omega)
        (fun j hj => by have := valid j hj; omega) mem good
      have eq : (p::q::tail).map (reverseSlot p 1) = (p::q::tail).map (move p leaf both) := by
        apply List.map_congr_left
        intro i hi
        simp [move,rsok i hi]
      constructor
      · apply fitsOrder p leaf both _ _ hp.1
        · by_cases he : tail = []
          · simp [he]
          · simp [hp.2.2 he]
        · intro i hi
          exact (ok (_,i) (get i (by omega) |> List.mem_zipIdx_iff_getElem?.mpr)).1
        · intro i hi
          have memi : i ∈ edges := by
            rcases hi with rfl | ⟨hd,rfl⟩
            · exact mem p hp.1 _ (List.mem_of_getLast? el)
            obtain ⟨j,hj,other⟩ := List.any_eq_true.mp hd
            have := valid j hj
            simp at other
            rwa [show 5-leaf = j by omega]
          have hv := valid i memi
          exact ⟨(ok (_,i) (List.mem_zipIdx_iff_getElem?.mpr (get i hv.2))).1,
            (good i (Or.inr memi)).2.2 hv.1⟩
      rw [eq]
      exact Roots.roots l hash 2 _ (fun i hi => ⟨Or.inl (rsok i hi),by simp [rank,rsok i hi]⟩)
    · contradiction
  · contradiction

def observations (hash : Roots.Hash) (raw : List Nat) : Option (List Roots.Observation) := do
  let (rs,cs) ← Wide.unpack raw
  rs.mapM (Roots.observe hash cs 2)

theorem wireRoots (hash : Roots.Hash) (raw out : List Nat) (h : canonical raw = some out) :
    ∃ ys, observations hash raw = some ys ∧ observations hash out = some ys := by
  unfold canonical at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨rs,cs⟩,hu,⟨r,d⟩,hr,e⟩ := h
  change some (Wide.pack 1 1 r d) = some out at e
  obtain ⟨fit,ys,h1,h2⟩ := orderRoots hash rs r cs d hr
  rw [← Option.some.inj e]
  exact ⟨ys,by simp [observations,hu,h1],by simp [observations,Wide.roundtrip 1 1 _ _ fit,h2]⟩

end Cells.Order
#print axioms Cells.Order.layout
#print axioms Cells.Order.checked
#print axioms Cells.Order.validSlot
#print axioms Cells.Order.body
#print axioms Cells.Order.fitsOrder
#print axioms Cells.Order.orderRoots
#print axioms Cells.Order.wireRoots

namespace Cells.Sharing

-- Turn a successful label extraction into a lookup for each used index.
theorem liftMap {α : Type} (rs : List Nat) (readOne : Nat → Option α)
    (ys : List α) (ok : rs.mapM readOne = some ys) (fallback : α) :
    ys = rs.map (fun i => (readOne i).getD fallback) ∧
    ∀ i ∈ rs, ∃ x ∈ ys, readOne i = some x := by
  induction rs generalizing ys with
  | nil => simp at ok; simp [←ok]
  | cons i rs ih =>
    rw [List.mapM_cons] at ok
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,xs,hxs,eq⟩ := ok
    obtain ⟨e,t⟩ := ih _ hxs
    change some (x::xs) = some ys at eq
    rw [← Option.some.inj eq]
    constructor
    · simp [hx,e]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · exact ⟨x,by simp,hx⟩
      · obtain ⟨y,hy,ey⟩ := t j m
        exact ⟨y,by simp [hy],ey⟩

def readLeaf (cs : List Record) (start j : Nat) : Option Nat := do
  guard (start ≤ j)
  let child ← cs[j]?
  let [x] := child.payload | none
  guard (67 ≤ x && x ≤ 68)
  return x-67

def ordinary (cs : List Record) (start : Nat) :=
  ∀ j c, cs[j]? = some c → c.special = false ∧ c.odd = false ∧
    (start ≤ j → c.refs = [])

theorem readLeafOk (cs : List Record) (start j x : Nat)
    (ord : ordinary cs start) (ok : readLeaf cs start j = some x) :
    start ≤ j ∧ x ≤ 1 ∧ cs[j]? = some (leaf x) := by
  unfold readLeaf at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hj,c,hc,t⟩ := ok
  simp [guard] at hj
  obtain ⟨hs,ho,h⟩ := ord j c hc
  split at t
  · rename_i label e
    obtain ⟨_,hl,eq⟩ := Option.bind_eq_some_iff.mp t
    simp [guard] at hl
    change some (label-67) = some x at eq
    have := Option.some.inj eq
    obtain ⟨s,o,p,rs⟩ := c
    simp at hs ho e h
    rw [hc]
    simp [leaf,hs,ho,h hj,e,hj]
    omega
  · contradiction

theorem readBranchOk (cs : List Record) (start i : Nat) (b : Branch)
    (ord : ordinary cs start) (ok : readBranch cs start i = some b) :
    valid b ∧ ∃ c, cs[i]? = some c ∧ c.payload = [65+b.1] ∧
      c.refs.mapM (readLeaf cs start) = some (children b) := by
  unfold readBranch at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨c,hc,m⟩ := ok
  split at m
  · rename_i label e
    simp only [Option.bind_eq_some_iff] at m
    obtain ⟨_,hl,xs,hxs,t⟩ := m
    change c.refs.mapM (readLeaf cs start) = some xs at hxs
    simp [guard] at hl
    have bound : ∀ x ∈ xs, x ≤ 1 := by
      obtain ⟨eq,mem⟩ := liftMap _ _ _ hxs 0
      intro x hx
      rw [eq] at hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,hy⟩ := mem j hj
      simpa [hy] using (readLeafOk cs start j y ord hy).2.1
    split at t
    · simp at t
      subst b
      simp [valid,children,bound,hc,e] at *
      exact ⟨hl.2,by omega,hxs⟩
    · simp at t
      subst b
      simp [valid,children,bound,hc,e] at *
      exact ⟨hl.2,by omega,hxs⟩
    · contradiction
  · contradiction

end Cells.Sharing
#print axioms Cells.Sharing.liftMap
#print axioms Cells.Sharing.readLeafOk
#print axioms Cells.Sharing.readBranchOk

namespace Cells.Sharing

def rename (cs : List Record) (start : Nat) (xs : List Branch) (i : Nat) :=
  if i = 0 then 0
  else if i < start then (branches xs).idxOf ((readBranch cs start i).getD (0,0,0))+1
  else (leaves xs).idxOf ((readLeaf cs start i).getD 0) + (branches xs).length + 1

def rank (start i : Nat) := if i = 0 then 2 else if i < start then 1 else 0

def live (cs : List Record) (start : Nat) (xs : List Branch) (i : Nat) :=
  i = 0 ∨ (0 < i ∧ i < start ∧ ∃ b ∈ xs, readBranch cs start i = some b) ∨
    (∃ x ∈ leaves xs, readLeaf cs start i = some x)

theorem parentSlot (xs : List Branch) (b : Branch) (hb : b ∈ xs) :
    (graph xs)[(branches xs).idxOf b + 1]? = some (parent xs b) := by
  have h := branchOrder xs
  simp only [root,List.map_map] at h
  exact List.map_eq_map_iff.mp h b hb

theorem leafSlot (xs : List Branch) (x : Nat) (hx : x ∈ leaves xs) :
    (graph xs)[(leaves xs).idxOf x + (branches xs).length + 1]? = some (leaf x) := by
  obtain ⟨b,hb,hx⟩ := (leafMem xs x).mp hx
  have h := childOrder xs b hb
  simp only [parent,List.map_map] at h
  exact List.map_eq_map_iff.mp h x hx

theorem rootLayout (cs : List Record) (start : Nat) (xs : List Branch) (r : Record)
    (hr : cs[0]? = some r) (payload : r.payload = [82])
    (pos : ∀ i ∈ r.refs, 0 < i ∧ i < start) (cut : 0 < start)
    (ord : ordinary cs start) (readOk : r.refs.mapM (readBranch cs start) = some xs) :
    Roots.Layout cs (graph xs) (live cs start xs) (rename cs start xs) (rank start) := by
  constructor
  intro i hi
  rcases hi with rfl | ⟨u,v,b,hb,ok⟩ | ⟨x,hx,ok⟩
  · obtain ⟨eq,used⟩ := liftMap _ _ _ readOk (0,0,0)
    obtain ⟨hs,ho,_⟩ := ord 0 r hr
    refine ⟨r,hr,hs,?_,?_⟩
    · change some (root xs) = _
      have refs : (root xs).refs = r.refs.map (rename cs start xs) := by
        change xs.map (fun b => (branches xs).idxOf b + 1) = _
        conv => lhs; arg 2; rw [eq]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        obtain ⟨u,v⟩ := pos i hi
        simp [rename,show i ≠ 0 by omega,v]
      exact congrArg some (by cases r; simp [root] at *; simp_all)
    · intro j hj
      obtain ⟨u,v⟩ := pos j hj
      exact ⟨Or.inr (Or.inl ⟨u,v,used j hj⟩),by simp [rank,show j ≠ 0 by omega,v]⟩
  · obtain ⟨_,c,hc,e,labels⟩ := readBranchOk cs start i b ord ok
    obtain ⟨hs,ho,_⟩ := ord i c hc
    obtain ⟨eq,used⟩ := liftMap _ _ _ labels 0
    refine ⟨c,hc,hs,?_,?_⟩
    · simp only [rename,show i ≠ 0 by omega,v,ok,Option.getD_some,ite_true,ite_false,
        parentSlot xs b hb]
      have refs : (parent xs b).refs = c.refs.map (rename cs start xs) := by
        simp only [parent,eq,List.map_map]
        apply List.map_congr_left
        intro j hj
        obtain ⟨x,_,hx⟩ := used j hj
        have h := (readLeafOk cs start j x ord hx).1
        simp [rename,show j ≠ 0 by omega,show ¬j < start by omega]
      simp [parent] at refs
      simp [parent,hs,ho,e,refs]
    · intro j hj
      obtain ⟨x,hx,ho⟩ := used j hj
      have h := (readLeafOk cs start j x ord ho).1
      refine ⟨Or.inr (Or.inr ⟨x,(leafMem xs x).mpr ⟨b,hb,hx⟩,ho⟩),?_⟩
      simp [rank,show j ≠ 0 by omega,show ¬j < start by omega,show i ≠ 0 by omega,v]
  · obtain ⟨h,_,hc⟩ := readLeafOk cs start i x ord ok
    exact ⟨leaf x,hc,rfl,by simp [rename,show i ≠ 0 by omega,show ¬i < start by omega,
      ok,leafSlot xs x hx,leaf],by simp [leaf]⟩
end Cells.Sharing
#print axioms Cells.Sharing.parentSlot
#print axioms Cells.Sharing.leafSlot
#print axioms Cells.Sharing.rootLayout

namespace Cells.Sharing

theorem childLabels (b : Branch) (v : valid b) (x : Nat) (hx : x ∈ children b) :
    x ≤ 1 := by
  unfold children at hx
  unfold valid at v
  split at hx <;> simp at hx <;> omega

def bounded (xs : List Branch) := xs.length ≤ 4 ∧ ∀ b ∈ xs, valid b

theorem layerSizes (xs : List Branch) (h : bounded xs) :
    (branches xs).length ≤ 4 ∧ (leaves xs).length ≤ 2 := by
  constructor
  · have uniq : (branches xs).Nodup := unique _
    exact Nat.le_trans (uniq.length_le_of_subset (fun b hb => (branchMem xs b).mp hb)) h.1
  · have uniq : (leaves xs).Nodup := unique _
    have sub : leaves xs ⊆ [0,1] := by
      intro x hx
      obtain ⟨b,hb,hx⟩ := (leafMem xs x).mp hx
      have := childLabels b (h.2 b hb) x hx
      simp; omega
    exact uniq.length_le_of_subset sub

theorem slot (label : Nat) (rs : List Nat) (l : label < 256)
    (c : rs.length ≤ 4) (u : ∀ j ∈ rs, j < 256) :
    let r : Record := ⟨false,false,[label],rs⟩
    Wide.valid 1 r ∧ (Wide.wire 1 r).length ≤ 7 := by
  have one : ∀ js : List Nat, (js.map (fun _ => 1)).sum = js.length := by
    intro js
    induction js <;> simp_all [Nat.add_comm]
  simp [Wide.valid,Record.valid,Wide.wire,Wide.many,Wide.emit,l,c,one]
  exact u

theorem fitsGraph (xs : List Branch) (h : bounded xs) :
    Wide.fits 1 1 [0] (graph xs) := by
  obtain ⟨pb,lb⟩ := layerSizes xs h
  have count : (graph xs).length ≤ 7 := by simp [graph]; omega
  have good : ∀ r ∈ graph xs, Wide.valid 1 r ∧ (Wide.wire 1 r).length ≤ 7 := by
    intro r hr
    simp only [graph,List.mem_cons,List.mem_append,List.mem_map] at hr
    rcases hr with rfl|⟨b,hb,rfl⟩|⟨x,hx,rfl⟩
    · apply slot
      · decide
      · simpa using h.1
      · intro j hj
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
        have := List.idxOf_lt_length_iff.mpr ((branchMem xs b).mpr hb)
        omega
    · have mem := (branchMem xs b).mp hb
      have v := h.2 b mem
      apply slot
      · unfold valid at v; omega
      · simp [children]; split <;> simp
      · intro j hj
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
        have := List.idxOf_lt_length_iff.mpr ((leafMem xs x).mpr ⟨b,mem,hx⟩)
        omega
    · obtain ⟨b,hb,hx⟩ := (leafMem xs x).mp hx
      have := childLabels b (h.2 b hb) x hx
      exact slot (67+x) [] (by omega) (by decide) (by simp)
  have body := Order.body _ (fun r hr => (good r hr).2)
  exact ⟨by decide,by decide,by decide,by decide,by simp; omega,by decide,
    by simp only [Nat.pow_one]; omega,by simp,fun r hr => (good r hr).1⟩

end Cells.Sharing
#print axioms Cells.Sharing.childLabels
#print axioms Cells.Sharing.layerSizes
#print axioms Cells.Sharing.slot
#print axioms Cells.Sharing.fitsGraph

namespace Cells.Sharing

theorem input (cs : List Record) (xs : List Branch) (ok : read cs = some xs) :
    bounded xs ∧ 2 ≤ xs.length ∧ (branches xs).length ≤ 2 ∧
    ∃ start, 0 < start ∧ Roots.Layout cs (graph xs) (live cs start xs)
      (rename cs start xs) (rank start) := by
  unfold read at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,r,hr,_,payload,_,links,_,_,_,hloop,readOk⟩ := ok
  simp [guard] at payload links
  let start := if r.refs.contains 2 then 3 else 2
  change r.refs.mapM (readBranch cs start) = some xs at readOk
  have cut : 0 < start := by unfold start; split <;> decide
  have pos : ∀ i ∈ r.refs, 0 < i ∧ i < start := by
    intro i hi
    have z := links.2 i hi
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · unfold start; split <;> decide
    · simp [start,hi]
  have ord : ordinary cs start := by
    have t := Order.checked hloop (fun (c,i) =>
      c.special = false ∧ c.odd = false ∧ (start ≤ i → c.refs = [])) (by
        intro x s e
        obtain ⟨_,h1,h2⟩ := Option.bind_eq_some_iff.mp e
        simp [guard] at h1
        unfold start
        split at h2 <;> split at h2
        all_goals simp [Option.bind_eq_some_iff,guard] at h2 <;> grind)
    intro i c h
    exact t (c,i) (List.mem_zipIdx_iff_getElem?.mpr h)
  let g := fun i => (readBranch cs start i).getD (0,0,0)
  obtain ⟨eq,mem⟩ := liftMap _ _ _ readOk (0,0,0)
  change xs = r.refs.map g at eq
  have len := congrArg List.length eq
  rw [List.length_map] at len
  have sub : branches xs ⊆ [g 1,g 2] := by
    intro b hb
    have m := (branchMem _ _).mp hb
    rw [eq] at m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    have z := links.2 j hj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> simp
  have uniq : (branches xs).Nodup := unique _
  refine ⟨⟨by omega,?_⟩,by omega,uniq.length_le_of_subset sub,
    start,cut,rootLayout cs start xs r hr payload.1 pos cut ord readOk⟩
  intro b hb
  rw [eq] at hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  obtain ⟨b,_,v⟩ := mem i hi
  simpa [g,v] using (readBranchOk cs start i b ord v).1

theorem roots (hash : Roots.Hash) (cs : List Record) (xs : List Branch) (ok : read cs = some xs) :
    Wide.fits 1 1 [0] (graph xs) ∧ ∃ y, Roots.observe hash cs 3 0 = some y ∧
      Roots.observe hash (graph xs) 3 0 = some y := by
  obtain ⟨h,_,_,start,_,layout⟩ := input cs xs ok
  have zero : live cs start xs 0 := Or.inl rfl
  obtain ⟨y,hy⟩ := Roots.success layout hash 3 0 zero (by simp [rank])
  exact ⟨fitsGraph xs h,y,hy,(Roots.equal layout hash 3 0 zero).symm.trans hy⟩

def observation (hash : Roots.Hash) (raw : List Nat) : Option Roots.Observation := do
  let ([0],cs) ← Wide.unpack raw | none
  Roots.observe hash cs 3 0

theorem wireRoot (hash : Roots.Hash) (raw out : List Nat) (h : canonical raw = some out) :
    ∃ y, observation hash raw = some y ∧ observation hash out = some y := by
  unfold canonical at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,hu,m⟩ := h
  split at m
  · rename_i cs
    obtain ⟨xs,ok,e⟩ := Option.bind_eq_some_iff.mp m
    change some (Wide.pack 1 1 [0] (graph xs)) = some out at e
    obtain ⟨fit,y,h1,h2⟩ := roots hash cs xs ok
    rw [← Option.some.inj e]
    exact ⟨y,by simp [observation,hu,h1],by simp [observation,Wide.roundtrip 1 1 _ _ fit,h2]⟩
  · contradiction

end Cells.Sharing
#print axioms Cells.Sharing.input
#print axioms Cells.Sharing.roots
#print axioms Cells.Sharing.wireRoot

namespace Cells.Sharing

def firstLeaf (xs : List Branch) := (branches xs).length + 1

theorem rootIndex (xs : List Branch) (i : Nat) :
    i+1 ∈ (root xs).refs ↔ i < (branches xs).length := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    rw [← Nat.add_right_cancel e]
    exact List.idxOf_lt_length_iff.mpr ((branchMem xs b).mpr hb)
  · intro h
    have uniq : (branches xs).Nodup := unique _
    exact List.mem_map.mpr ⟨(branches xs)[i],(branchMem xs _).mp (List.getElem_mem h),
      by simp [uniq.idxOf_getElem i h]⟩

theorem nonempty (xs : List Branch) (lower : 2 ≤ xs.length) :
    0 < (branches xs).length ∧ 0 < (leaves xs).length := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil xs (by intro e; simp [e] at lower)
  have head : b.2.1 ∈ children b := by unfold children; split <;> simp
  exact ⟨List.length_pos_of_mem ((branchMem xs b).mpr hb),
    List.length_pos_of_mem ((leafMem xs _).mpr ⟨b,hb,head⟩)⟩

theorem graphShape (xs : List Branch) (h : bounded xs) (i : Nat) (r : Record)
    (hr : (graph xs)[i]? = some r) :
    r.special = false ∧ r.odd = false ∧
    (firstLeaf xs ≤ i → r.refs = [] ∧ (r.payload = [67] ∨ r.payload = [68])) := by
  cases i with
  | zero =>
    simp [graph] at hr
    simp [←hr,root,firstLeaf]
  | succ j =>
    simp only [graph,List.getElem?_cons_succ] at hr
    by_cases hj : j < (branches xs).length
    · rw [List.getElem?_append_left (by simpa), List.getElem?_map] at hr
      simp [List.getElem?_eq_getElem hj] at hr
      simp [←hr,parent,firstLeaf,show ¬(branches xs).length ≤ j by omega]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_map] at hr
      cases e : (leaves xs)[j - ((branches xs).map (parent xs)).length]? with
      | none => rw [e] at hr; contradiction
      | some x =>
        rw [e] at hr
        have mem := List.getElem_mem (List.getElem?_eq_some_iff.mp e).choose
        obtain ⟨m,hx⟩ := List.getElem?_eq_some_iff.mp e
        have t : x ∈ leaves xs := hx ▸ mem
        obtain ⟨b,hb,hm⟩ := (leafMem xs x).mp t
        have bound := childLabels b (h.2 b hb) x hm
        simp at hr
        simp [←hr,leaf]
        omega

theorem labelsBack (xs : List Branch) (h : bounded xs) (b : Branch) (hb : b ∈ xs) :
    (parent xs b).refs.mapM (readLeaf (graph xs) (firstLeaf xs)) = some (children b) := by
  simp only [parent,List.mapM_map]
  let f := fun x => (leaves xs).idxOf x + (branches xs).length + 1
  have eq := Roots.mapSame (children b) (readLeaf (graph xs) (firstLeaf xs) ∘ f) some (by
    intro x hx
    have m := (leafMem xs x).mpr ⟨b,hb,hx⟩
    have small := childLabels b (h.2 b hb) x hx
    have l := leafSlot xs x m
    have low : firstLeaf xs ≤ f x := by unfold firstLeaf f; omega
    change (graph xs)[f x]? = _ at l
    simp [Function.comp_apply,readLeaf,low,l,leaf,guard,show 67+x ≤ 68 by omega])
  rw [eq]
  change (children b).mapM (fun x => pure (id x)) = _
  rw [List.mapM_pure,List.map_id]
  rfl

theorem branchBack (xs : List Branch) (h : bounded xs) (b : Branch) (hb : b ∈ xs) :
    readBranch (graph xs) (firstLeaf xs) ((branches xs).idxOf b+1) = some b := by
  have hl := labelsBack xs h b hb
  have v := h.2 b hb
  have a : 65+b.1 ≤ 66 := by unfold valid at v; omega
  unfold readBranch
  rw [parentSlot xs b hb]
  change (do
    guard (65 ≤ 65+b.1 && 65+b.1 ≤ 66)
    let labels ← (parent xs b).refs.mapM (readLeaf (graph xs) (firstLeaf xs))
    match labels with
    | [x] => pure (65+b.1-65,x,0)
    | [x,y] => pure (65+b.1-65,x,y+1)
    | _ => none) = some b
  rw [hl]
  obtain ⟨l,x,t⟩ := b
  simp only at a
  by_cases eq : t = 0 <;> simp [guard,a,children,eq] <;> omega

end Cells.Sharing
#print axioms Cells.Sharing.rootIndex
#print axioms Cells.Sharing.nonempty
#print axioms Cells.Sharing.graphShape
#print axioms Cells.Sharing.labelsBack
#print axioms Cells.Sharing.branchBack

namespace Cells.Sharing

theorem loopOk {α : Type} {f : α → PUnit → Option (ForInStep PUnit)}
    {xs : List α} (step : ∀ x ∈ xs, f x PUnit.unit = some (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = some PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,step x (by simp)]
    exact ih (fun a ha => step a (by simp [ha]))

theorem graphRead (xs : List Branch) (h : bounded xs) (u : 2 ≤ xs.length)
    (b : (branches xs).length ≤ 2) : read (graph xs) = some xs := by
  obtain ⟨pb,lb⟩ := nonempty xs u
  have n := (layerSizes xs h).2
  have gl : (graph xs).length = 1 + (branches xs).length + (leaves xs).length := by
    simp [graph]; omega
  have one : (root xs).refs.contains 1 := by
    simp only [List.contains_iff_mem]
    exact (rootIndex xs 0).mpr pb
  have two : (if (root xs).refs.contains 2 then 3 else 2) = firstLeaf xs := by
    have e : (root xs).refs.contains 2 ↔ 1 < (branches xs).length := by
      rw [List.contains_iff_mem]; exact rootIndex xs 1
    unfold firstLeaf
    split
    · rename_i hp; have := e.mp hp; omega
    · rename_i hp; have := mt e.mpr hp; omega
  have refs : (root xs).refs.all (fun i => i == 1 || i == 2) := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have := List.idxOf_lt_length_iff.mpr ((branchMem xs x).mpr hx)
    simp; omega
  have rootOk : (graph xs)[0]? = some (root xs) := rfl
  have bound : (root xs).refs.length = xs.length := by simp [root]
  have c : 3 ≤ (graph xs).length ∧ (graph xs).length ≤ 5 := by omega
  have d : firstLeaf xs < (graph xs).length ∧ (graph xs).length ≤ firstLeaf xs + 2 := by
    unfold firstLeaf; omega
  have lab : (root xs).payload = [82] := rfl
  unfold read
  simp only [bind,Option.bind_eq_some_iff]
  refine ⟨(),by simp [guard,c],_,rootOk,(),by simp [guard,lab,bound,u,h.1],
    (),by rw [one,refs]; rfl,(),by rw [two]; simp [guard,d],PUnit.unit,?_,?_⟩
  · rw [two]
    apply loopOk
    intro y hy
    obtain ⟨c,i⟩ := y
    obtain ⟨hs,ho,extra⟩ := graphShape xs h i c (List.mem_zipIdx_iff_getElem?.mp hy)
    by_cases hi : firstLeaf xs ≤ i
    · obtain ⟨hr,hp⟩ := extra hi
      rcases hp with hp|hp <;> simp [guard,hs,ho,hr,hp,hi]
    · simp [guard,hs,ho,hi]
  · rw [two]
    simp only [root,List.mapM_map]
    rw [Roots.mapSame xs (readBranch (graph xs) (firstLeaf xs) ∘ fun b => (branches xs).idxOf b + 1) some (fun x hx => branchBack xs h x hx)]
    change xs.mapM (fun x => pure (id x)) = _
    rw [List.mapM_pure,List.map_id]
    rfl

theorem idempotent (raw out : List Nat) (h : canonical raw = some out) :
    canonical out = some out := by
  unfold canonical at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,m⟩ := h
  split at m
  · rename_i cs
    obtain ⟨xs,ok,e⟩ := Option.bind_eq_some_iff.mp m
    change some (Wide.pack 1 1 [0] (graph xs)) = some out at e
    obtain ⟨v,u,b,_⟩ := input _ xs ok
    rw [← Option.some.inj e]
    exact serialized _ xs (fitsGraph xs v) (graphRead xs v u b)
  · contradiction

end Cells.Sharing
#print axioms Cells.Sharing.loopOk
#print axioms Cells.Sharing.graphRead
#print axioms Cells.Sharing.idempotent

namespace Cells.Order

def labelled (c : Record) (lo : Nat) :=
  c.odd = false ∧ c.special = false ∧ c.payload.length = 1 ∧
  (c.payload[0]! = lo ∨ c.payload[0]! = lo+1)

def parentRow (c : Record) (n : Nat) :=
  labelled c 65 ∧ c.refs ≠ [] ∧ c.refs.length ≤ 4 ∧ ∀ j ∈ c.refs, 2 ≤ j ∧ j < n

def leafRow (c : Record) := labelled c 67 ∧ c.refs = []

theorem mappedParent (l : Nat) (both : Bool) (r : Record)
    (h : parentRow r 4) :
    parentRow (parent l both r) (3+both.toNat) := by
  obtain ⟨lab,ne,c,_⟩ := h
  refine ⟨lab,by simp [parent,ne],by simpa [parent],?_⟩
  intro j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
  cases both <;> simp [link,reverseSlot] <;> split <;> decide

theorem fixedParent (both : Bool) (r : Record) (h : parentRow r (3+both.toNat)) :
    parent (2+both.toNat) both r = r := by
  have eq : r.refs.map (link (2+both.toNat) both) = r.refs.map id := by
    apply List.map_congr_left
    intro j hj
    have b := h.2.2.2 j hj
    cases both <;> simp [link,reverseSlot] at * <;> (first | omega | split <;> omega)
  simp [parent,eq]

theorem oneLayer (tail : List Nat) (a b c : Record)
    (ht : tail = [] ∨ tail = [1])
    (ha : parentRow a 3) (hb : parentRow b 3) (hc : leafRow c)
    (diff : b.payload ≠ a.payload) (last : b.refs.getLast? = some 2)
    (edges : different 2 (b.refs ++ a.refs) = false) :
    reorder (1::0::tail) [a,b,c] = some (1::0::tail,[a,b,c]) := by
  have fa := fixedParent false a ha
  have fb := fixedParent false b hb
  obtain ⟨⟨oa,sa,la,xa⟩,na,ca,ra⟩ := ha
  obtain ⟨⟨ob,sb,lb,xb⟩,nb,cb,rb⟩ := hb
  obtain ⟨⟨oc,sc,lc,xc⟩,rc⟩ := hc
  have t : (tail.isEmpty || tail == [1]) = true := by simp; grind
  have r : tail.map (reverseSlot 1 1) = tail := by rcases ht with rfl|rfl <;> rfl
  simp [la] at xa
  simp [lb] at xb
  simp [lc] at xc
  simp [reorder,List.forIn_cons,guard,t,oa,sa,la,na,ca,ob,sb,lb,nb,cb,oc,sc,lc,rc,diff,last,edges,r]
  rw [ite_eq_left xa,ite_eq_left ra,ite_eq_left xb,ite_eq_left rb,ite_eq_left xc]
  change some (1::0::tail,[parent 2 false a,parent 2 false b,c]) = _
  rw [show parent 2 false a = a from fa,show parent 2 false b = b from fb]

theorem twoLayers (tail : List Nat) (a b c d : Record)
    (ht : tail = [] ∨ tail = [1])
    (ha : parentRow a 4) (hb : parentRow b 4) (hc : leafRow c) (hd : leafRow d) (other : d.payload ≠ c.payload)
    (diff : b.payload ≠ a.payload) (last : b.refs.getLast? = some 3)
    (edges : different 3 (b.refs ++ a.refs) = true) :
    reorder (1::0::tail) [a,b,c,d] = some (1::0::tail,[a,b,c,d]) := by
  have fa := fixedParent true a ha
  have fb := fixedParent true b hb
  obtain ⟨⟨oa,sa,la,xa⟩,na,ca,ra⟩ := ha
  obtain ⟨⟨ob,sb,lb,xb⟩,nb,cb,rb⟩ := hb
  obtain ⟨⟨oc,sc,lc,xc⟩,rc⟩ := hc
  obtain ⟨⟨od,sd,ld,xd⟩,rd⟩ := hd
  have t : (tail.isEmpty || tail == [1]) = true := by simp; grind
  have r : tail.map (reverseSlot 1 1) = tail := by rcases ht with rfl|rfl <;> rfl
  simp [la] at xa
  simp [lb] at xb
  simp [lc] at xc
  simp [ld] at xd
  simp [reorder,List.forIn_cons,guard,t,oa,sa,la,na,ca,ob,sb,lb,nb,cb,oc,sc,lc,rc,od,sd,ld,rd,other,diff,last,edges,r]
  rw [ite_eq_left xa,ite_eq_left ra,ite_eq_left xb,ite_eq_left rb,ite_eq_left xc,ite_eq_left xd]
  change some (1::0::tail,[parent 3 true a,parent 3 true b,c,d]) = _
  rw [show parent 3 true a = a from fa,show parent 3 true b = b from fb]

theorem discoveryBack (l : Nat) (edges : List Nat) (both : Bool)
    (e : different l edges = both) :
    different (2+both.toNat) (edges.map (link l both)) = both := by
  subst both
  cases h : different l edges
  · simp [different,link,reverseSlot]
  · obtain ⟨x,hx,ne⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨link l true x,List.mem_map_of_mem hx,by
      simp at ne
      simp [link,reverseSlot,Ne.symm ne]⟩

theorem layerBack (tail : List Nat) (ht : tail = [] ∨ tail = [1]) (a b : Record)
    (ha : parentRow a 4) (hb : parentRow b 4) (diff : b.payload ≠ a.payload)
    (l : Nat) (last : b.refs.getLast? = some l)
    (both : Bool) (e : different l (b.refs ++ a.refs) = both)
    (f : Nat → Record) (hl : leafRow (f l))
    (h2 : both → leafRow (f (5-l)) ∧ (f l).payload ≠ (f (5-l)).payload) :
    let ds := [parent l both a,parent l both b] ++ layer l (5-l) both f
    reorder (1::0::tail) ds = some (1::0::tail,ds) := by
  have ca := mappedParent l both a ha
  have cb := mappedParent l both b hb
  have endRef : (parent l both b).refs.getLast? = some (2+both.toNat) := by
    simp [parent,List.getLast?_map,last,link,reverseSlot]
  have refs := discoveryBack l _ both e
  rw [List.map_append] at refs
  cases both
  · exact oneLayer tail _ _ _ ht ca cb hl diff endRef refs
  · exact twoLayers tail _ _ _ _ ht ca cb (h2 rfl).1 hl (h2 rfl).2 diff endRef refs

end Cells.Order
#print axioms Cells.Order.mappedParent
#print axioms Cells.Order.fixedParent
#print axioms Cells.Order.oneLayer
#print axioms Cells.Order.twoLayers
#print axioms Cells.Order.discoveryBack
#print axioms Cells.Order.layerBack

namespace Cells.Order

def row (cs : List Record) (c : Record) (i : Nat) :=
  (i%2 = 1 → c.payload ≠ (atIndex cs (i-1)).payload) ∧
  (i < 2 → parentRow c cs.length) ∧ (2 ≤ i → leafRow c)

theorem again (rs out : List Nat) (cs ds : List Record)
    (h : reorder rs cs = some (out,ds)) : reorder out ds = some (out,ds) := by
  unfold reorder at h
  split at h
  · rename_i p q tail
    simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,hp,_,hlen,_,hloop,hres⟩ := h
    simp [guard] at hp hlen
    have valid := checked hloop (fun (c,i) => row cs c i) (by
      intro x s e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨_,h1,_,lab,h2⟩ := e
      simp [guard] at h1 lab
      obtain ⟨c,i⟩ := x
      simp [row,parentRow,leafRow,labelled,atIndex]
      split at h2
      · obtain ⟨_,distinct,h2⟩ := Option.bind_eq_some_iff.mp h2
        simp [guard] at distinct
        split at h2 <;> simp [Option.bind_eq_some_iff,guard] at h2 <;> grind
      · split at h2 <;> simp [Option.bind_eq_some_iff,guard] at h2 <;> grind)
    have rows : ∀ i, i < cs.length → row cs (atIndex cs i) i := by
      intro i hi
      exact valid (_,i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [atIndex,List.getElem?_eq_getElem hi]))
    have parentOk : ∀ i, i < 2 → parentRow (atIndex cs i) 4 := by
      intro i hi
      obtain ⟨a,b,c,d⟩ := (rows i (by omega)).2.1 hi
      exact ⟨a,b,c,fun j hj => by have := d j hj; omega⟩
    have distinct := (rows 1 (by omega)).1 rfl
    have diff : (atIndex cs p).payload ≠ (atIndex cs q).payload := by
      rcases (show (p=0 ∧ q=1) ∨ (p=1 ∧ q=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Ne.symm distinct
      · exact distinct
    split at hres
    · rename_i l el
      let edges := (atIndex cs p).refs ++ (atIndex cs q).refs
      let both := different l edges
      have bounds : ∀ j ∈ edges, 2 ≤ j ∧ j < cs.length := by
        intro j hj
        rcases List.mem_append.mp hj with hj|hj
        · exact ((rows p (by omega)).2.1 (by omega)).2.2.2 j hj
        · exact ((rows q (by omega)).2.1 (by omega)).2.2.2 j hj
      have hl := bounds l (List.mem_append.mpr (.inl (List.mem_of_getLast? el)))
      have h2 : both → leafRow (atIndex cs (5-l)) ∧
          (atIndex cs l).payload ≠ (atIndex cs (5-l)).payload := by
        intro has
        obtain ⟨j,hj,d⟩ := List.any_eq_true.mp has
        have bj := bounds j hj
        simp at d
        have other := (rows 3 (by omega)).1 rfl
        have pair : l = 2 ∨ l = 3 := by omega
        constructor
        · exact (rows _ (by omega)).2.2 (by omega)
        · rcases pair with rfl|rfl
          · exact Ne.symm other
          · exact other
      have ht : tail.map (reverseSlot p 1) = [] ∨ tail.map (reverseSlot p 1) = [1] := by
        by_cases z : tail = []
        · simp [z]
        · simp [hp.2.2 z,reverseSlot]
      have fixed := layerBack _ ht _ _ (parentOk q (by omega)) (parentOk p (by omega))
        diff l el both rfl (atIndex cs) ((rows l hl.2).2.2 hl.1) h2
      have ep : reverseSlot p 1 p = 1 := by simp [reverseSlot]
      have eq : reverseSlot p 1 q = 0 := by simp [reverseSlot,show p ≠ q by omega]
      change some ((p::q::tail).map (reverseSlot p 1),cells p l both (atIndex cs)) =
        some (out,ds) at hres
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hres)
      simp only [List.map_cons,ep,eq,cells,show 1-p = q by omega]
      exact fixed
    · contradiction
  · contradiction

theorem idempotent (raw out : List Nat) (h : canonical raw = some out) :
    canonical out = some out := by
  unfold canonical at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨rs,cs⟩,_,⟨r,d⟩,hr,e⟩ := h
  change some (Wide.pack 1 1 r d) = some out at e
  rw [← Option.some.inj e]
  exact serialized r r d d (orderRoots id rs r cs d hr).1 (again rs r cs d hr)

end Cells.Order
#print axioms Cells.Order.again
#print axioms Cells.Order.idempotent

-- Scan all table entries including disconnected components. The forward
-- pass records the longest incoming path. Reversing the list and swapping
-- each edge instead measures the longest path from a record to a leaf.
namespace Cells.Depth

abbrev Edge := Nat × Nat
abbrev Heights := Nat → Nat

def step (h : Heights) (e : Edge) : Heights :=
  fun i => if i = e.2 then max (h i) (h e.1 + 1) else h i

def run (es : List Edge) (h : Heights) : Heights := es.foldl step h

def Rising (es : List Edge) (h : Heights) : Prop := ∀ e ∈ es, h e.1 < h e.2

def Schedule (es : List Edge) : Prop :=
  (∀ e ∈ es, e.1 ≠ e.2) ∧ es.Pairwise (fun a b => a.1 ≠ b.2)

def dual (es : List Edge) := es.reverse.map Prod.swap

variable {es : List Edge}

theorem untouched (i : Nat) (miss : ∀ e ∈ es, i ≠ e.2) (h : Heights) :
    run es h i = h i := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at miss
    change run es (step h e) i = _
    rw [ih miss.2]
    simp [step,miss.1]

theorem grows (i : Nat) (es : List Edge) (h : Heights) : h i ≤ run es h i := by
  induction es generalizing h with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    refine Nat.le_trans ?_ (ih (step h e))
    unfold step
    split <;> omega

theorem rises (s : Schedule es) (h : Heights) : Rising es (run es h) := by
  induction es generalizing h with
  | nil => simp [Rising]
  | cons e es ih =>
    obtain ⟨ne,order⟩ := s
    simp only [List.mem_cons,forall_eq_or_imp] at ne
    rw [List.pairwise_cons] at order
    change Rising _ (run es (step h e))
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [untouched a.1 order.1]
      apply Nat.lt_of_lt_of_le _ (grows _ _ _)
      simp [step,ne.1]
      omega
    · exact ih ⟨ne.2,order.2⟩ (step h e) a ha

theorem minimal {u h : Heights} (r : Rising es u) (init : ∀ i, h i ≤ u i) :
    ∀ i, run es h i ≤ u i := by
  induction es generalizing h with
  | nil => exact init
  | cons e es ih =>
    simp only [Rising,List.mem_cons,forall_eq_or_imp] at r
    apply ih r.2 (h := step h e)
    intro i
    unfold step
    split
    · subst i
      exact Nat.max_le.mpr ⟨ (init _),Nat.lt_of_le_of_lt (init _) r.1⟩
    exact init _

theorem dualSchedule (s : Schedule es) : Schedule (dual es) := by
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact Ne.symm (s.1 a (List.mem_reverse.mp ha))
  · rw [dual,List.pairwise_map,List.pairwise_reverse]
    exact s.2.imp (fun h => Ne.symm h)

def fits (es : List Edge) (bound : Nat) : Prop := ∀ i, run es (fun _ => 0) i ≤ bound

theorem dualFits (s : Schedule es) (b : Nat) (h : fits es b) : fits (dual es) b := by
  let u := run es (fun _ => 0)
  have r : Rising (dual es) (fun i => b-u i) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    change b - u a.2 < b - u a.1
    have l : u a.1 < u a.2 := rises s _ a (List.mem_reverse.mp ha)
    have t : u a.2 ≤ b := h _
    omega
  intro i
  exact Nat.le_trans (minimal r (h := fun _ => 0) (fun _ => Nat.zero_le _) i) (Nat.sub_le _ _)

theorem sameBound (s : Schedule es) (b : Nat) : fits es b ↔ fits (dual es) b := by
  refine ⟨dualFits s b,fun h => ?_⟩
  have inv : dual (dual es) = es := by
    simp [dual,←List.map_reverse,Function.comp_def]
  simpa only [inv] using dualFits (dualSchedule s) b h

def block (p : Record × Nat) : List Edge := p.1.refs.map (p.2,·)
def graph (cs : List Record) := cs.zipIdx.flatMap block

theorem ordered (cs : List Record)
    (valid : ∀ p ∈ cs.zipIdx, ∀ j ∈ p.1.refs, p.2 < j) : Schedule (graph cs) := by
  constructor
  · intro e he
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Nat.ne_of_lt (valid p hp j hj)
  rw [graph,List.pairwise_flatMap]
  constructor
  · intro p hp
    rw [block,List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj _
    exact Nat.ne_of_lt (valid p hp _ (List.getElem_mem _))
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt e he f hf
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  have l := valid _ (List.getElem_mem hj) y hy
  apply Nat.ne_of_lt
  apply Nat.lt_trans _ l
  simp [lt]

def asHeight (a : Array Nat) : Heights := fun i => a[i]?.getD 0

def raiseEdge (a : Array Nat) (e : Edge) : Array Nat :=
  a.setIfInBounds e.2 (max (asHeight a e.2) (asHeight a e.1 + 1))

def scan (b : Nat) : List Edge → Array Nat → Bool
  | [], _ => true
  | e::rest, a =>
    if asHeight a e.1 + 1 > b then false else scan b rest (raiseEdge a e)

def inside (n : Nat) (xs : List Edge) : Prop := ∀ e ∈ xs, e.1 < n ∧ e.2 < n

theorem raised (a : Array Nat) (e : Edge) (le : e.2 < a.size) :
    asHeight (raiseEdge a e) = step (asHeight a) e := by
  funext i
  by_cases hi : i = e.2
  · simp [raiseEdge,asHeight,step,hi,le]
  simp [raiseEdge,asHeight,step,Array.getElem?_setIfInBounds_ne (Ne.symm hi),hi]

theorem scanIff (a : Array Nat) (b : Nat) (range : inside a.size es)
    (start : ∀ i, asHeight a i ≤ b) :
    scan b es a = true ↔ ∀ i, run es (asHeight a) i ≤ b := by
  induction es generalizing a with
  | nil => exact ⟨fun _ => start, fun _ => rfl⟩
  | cons e es ih =>
    simp only [inside,List.mem_cons,forall_eq_or_imp] at range
    rw [scan]
    change _ ↔ ∀ i, run es (step (asHeight a) e) i ≤ b
    split
    · rename_i high
      constructor
      · simp
      intro h
      have g := Nat.le_trans (grows e.2 es _) (h e.2)
      simp [step] at g
      omega
    · rename_i low
      rw [←raised a e range.1.2]
      apply ih
      · simpa [inside,raiseEdge] using range.2
      intro i
      rw [raised a e range.1.2]
      specialize start i
      unfold step
      split <;> omega

def check (n b : Nat) (es : List Edge) := scan b es (Array.replicate n 0)

theorem checkIff {n : Nat} (b : Nat) (range : inside n es) : check n b es = true ↔ fits es b := by
  have z : asHeight (Array.replicate n 0) = fun _ => 0 := by
    funext i
    simp [asHeight,Array.getElem?_replicate]
    split <;> rfl
  rw [check,scanIff,z]
  · rfl
  · simpa using range
  · simp [z]

theorem reverseCheck {n : Nat} (b : Nat) (s : Schedule es) (range : inside n es) :
    check n b es = check n b (dual es) := by
  have r : inside n (dual es) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact (range a (List.mem_reverse.mp ha)).symm
  exact Bool.eq_iff_iff.mpr ((checkIff b range).trans ((sameBound s b).trans (checkIff b r).symm))

theorem bothDirections (cs : List Record) (b : Nat)
    (valid : cs.zipIdx.all (fun p => p.1.refs.all (forward p.2 cs.length)) = true) :
    check cs.length b (graph cs) = check cs.length b (dual (graph cs)) := by
  simp only [List.all_eq_true,forward,decide_eq_true_eq] at valid
  apply reverseCheck b (ordered cs (fun p hp j hj => (valid p hp j hj).1))
  intro e he
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,r⟩ := valid p hp j hj
  exact ⟨Nat.lt_trans l r,r⟩

theorem edgeBound (cs : List Record) (valid : ∀ c ∈ cs, c.refs.length ≤ 4) :
    (graph cs).length ≤ 4*cs.length := by
  have aux (l : List (Record × Nat)) (h : ∀ p ∈ l, p.1.refs.length ≤ 4) :
      (l.flatMap block).length ≤ 4*l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.mem_cons,forall_eq_or_imp] at h
      specialize ih h.2
      simp only [List.flatMap_cons,List.length_append,List.length_cons,block,List.length_map]
      omega
  unfold graph
  simpa using aux cs.zipIdx (by
    rintro ⟨c,i⟩ hp
    apply valid
    rw [(List.mem_zipIdx hp).2.2]
    exact List.getElem_mem _)

open Cells.Roots

def Valid (cs : List Record) : Prop :=
  ∀ p ∈ cs.zipIdx, ∀ j ∈ p.1.refs, p.2 < j ∧ j < cs.length

def Plain (cs : List Record) := ∀ c ∈ cs, c.special = false

variable {cs : List Record} {i : Nat} {c : Record}

theorem listed (hc : cs[i]? = some c) : (c,i) ∈ cs.zipIdx := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hc
  exact List.mem_iff_getElem.mpr ⟨i,by simpa,by simp⟩

theorem numbered (v : Valid cs) (p : Plain cs) :
    Layout cs cs (· < cs.length) id (fun k => cs.length - 1 - k) := by
  constructor
  intro i hi
  have hc : cs[i]? = some cs[i] := by simp
  refine ⟨cs[i],hc,p _ (List.getElem_mem hi),by simpa only [id,List.map_id] using hc,?_⟩
  intro j hj
  obtain ⟨l,r⟩ := v _ (listed hc) j hj
  change i < j at l
  exact ⟨r,by omega⟩

theorem stable (v : Valid cs) (p : Plain cs) (hash : Hash)
    (fuel : Nat) (hi : i < cs.length) (enough : cs.length - 1 - i < fuel) :
    observe hash cs fuel i = observe hash cs (fuel+1) i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨c,hc,o,_,desc⟩ := (numbered v p).step i hi
    have eq := mapSame c.refs (observe hash cs fuel) (observe hash cs (fuel+1)) (by
      intro j hj
      obtain ⟨l,r⟩ := desc j hj
      exact ih l (by omega))
    conv => lhs; rw [observe]
    conv => rhs; rw [observe]
    simp [hc,o,guard,eq]

def value (cs : List Record) (hash : Hash) (i : Nat) :=
  (observe hash cs cs.length i).getD (0,[])

theorem valueOk (v : Valid cs) (p : Plain cs) (hash : Hash) (hi : i < cs.length) :
    observe hash cs cs.length i = some (value cs hash i) := by
  obtain ⟨x,h⟩ := success (numbered v p) hash cs.length i hi (by omega)
  simp [value,h]

theorem valueEq (v : Valid cs) (p : Plain cs) (hash : Hash) (hc : cs[i]? = some c) :
    value cs hash i = combine hash c (c.refs.map (value cs hash)) := by
  have hi := (List.getElem?_eq_some_iff.mp hc).choose
  have xs : c.refs.mapM (observe hash cs cs.length) = some (c.refs.map (value cs hash)) := by
    have a := mapSame c.refs (observe hash cs cs.length) (some ∘ value cs hash)
      (fun j hj => valueOk v p hash (v _ (listed hc) j hj).2)
    rw [a,←List.mapM_map]
    generalize c.refs.map (value cs hash) = ys
    induction ys <;> simp_all
  apply Option.some.inj
  rw [←valueOk v p hash hi,stable v p hash _ hi (by omega),observe]
  simp [hc,p _ (List.mem_of_getElem? hc),guard,xs]

theorem foldBound (xs : List Nat) (a b : Nat) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.max_le,List.mem_cons,forall_eq_or_imp]
    exact and_assoc

def depth (cs : List Record) (hash : Hash) (i : Nat) := (value cs hash i).1

theorem depthBound (v : Valid cs) (p : Plain cs) (hash : Hash) (hc : cs[i]? = some c) (b : Nat) :
    depth cs hash i ≤ b ↔ ∀ j ∈ c.refs, depth cs hash j < b := by
  unfold depth
  rw [valueEq v p hash hc]
  simp [combine,foldBound,Nat.succ_le_iff]

theorem risingIff (h : Heights) :
    Rising (dual (graph cs)) h ↔ ∀ a ∈ cs.zipIdx, ∀ j ∈ a.1.refs, h j < h a.2 := by
  simp [Rising,dual,graph,block]
  exact ⟨fun f a b h j hj => f j b b j a h hj rfl rfl, by
    rintro f _ _ b j a h hj rfl rfl
    exact f a b h j hj⟩

theorem levelRises (v : Valid cs) (p : Plain cs) (hash : Hash) :
    Rising (dual (graph cs)) (depth cs hash) := by
  apply (risingIff _).mpr
  rintro ⟨c,i⟩ hi
  have hc : cs[i]? = some c := by
    obtain ⟨_,le,e⟩ := List.mem_zipIdx hi
    simp at le e
    exact List.getElem?_eq_some_iff.mpr ⟨le,e.symm⟩
  exact (depthBound v p hash hc _).mp (Nat.le_refl _)

theorem dominates (v : Valid cs) (p : Plain cs) (hash : Hash) (h : Heights)
    (r : Rising (dual (graph cs)) h) (i : Nat) (hi : i < cs.length) : depth cs hash i ≤ h i := by
  have hc : cs[i]? = some cs[i] := by simp
  apply (depthBound v p hash hc _).mpr
  intro j hj
  have l := (risingIff _).mp r _ (listed hc) j hj
  exact Nat.lt_of_le_of_lt (dominates v p hash h r j (v _ (listed hc) j hj).2) l
termination_by h i

theorem scheduled (v : Valid cs) : Schedule (graph cs) :=
  ordered cs (fun a ha j hj => (v a ha j hj).1)

theorem exactDepth (v : Valid cs) (p : Plain cs) (hash : Hash) (hi : i < cs.length) :
    run (dual (graph cs)) (fun _ => 0) i = depth cs hash i :=
  Nat.le_antisymm (minimal (levelRises v p hash) (fun _ => Nat.zero_le _) i)
    (dominates v p hash _ (rises (dualSchedule (scheduled v)) _) i hi)

theorem approved (v : Valid cs) (p : Plain cs) (hash : Hash) (b : Nat) :
    fits (graph cs) b ↔ ∀ i, i < cs.length → depth cs hash i ≤ b := by
  rw [sameBound (scheduled v)]
  constructor
  · intro ok i hi
    rw [←exactDepth v p hash hi]
    exact ok i
  intro ok i
  by_cases hi : i < cs.length
  · rw [exactDepth v p hash hi]
    exact ok i hi
  have no : ∀ e ∈ dual (graph cs), i ≠ e.2 := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp (List.mem_reverse.mp ha)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,r⟩ := v q hq j hj
    change i ≠ q.2
    omega
  rw [untouched i no]
  exact Nat.zero_le _

theorem acceptedDepth (v : Valid cs) (p : Plain cs) (hash : Hash) (b : Nat) :
    check cs.length b (graph cs) = true ↔ ∀ i, i < cs.length → depth cs hash i ≤ b := by
  rw [←approved v p hash b]
  apply checkIff
  intro e he
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,r⟩ := v a ha j hj
  exact ⟨Nat.lt_trans l r,r⟩

-- Mirror the natural number formula in cells/specs/Lib.antt.
def nextHeight (parent prior : Nat) : Nat :=
  if parent < 1024 then (if parent < prior then prior else parent+1) else 0

theorem sentinel (parent prior : Nat) : nextHeight parent prior = 0 ↔ parent+1 > 1024 := by
  unfold nextHeight
  split
  · split <;> omega
  omega

theorem update (e : Edge) (h : Heights) (ok : h e.1 + 1 ≤ 1024) :
    nextHeight (h e.1) (h e.2) = step h e e.2 := by
  simp [nextHeight,step,show h e.1 < 1024 by omega]
  split <;> omega

end Cells.Depth

#print axioms Cells.Depth.untouched
#print axioms Cells.Depth.grows
#print axioms Cells.Depth.rises
#print axioms Cells.Depth.minimal
#print axioms Cells.Depth.dualSchedule
#print axioms Cells.Depth.dualFits
#print axioms Cells.Depth.sameBound
#print axioms Cells.Depth.ordered
#print axioms Cells.Depth.raised
#print axioms Cells.Depth.scanIff
#print axioms Cells.Depth.checkIff
#print axioms Cells.Depth.reverseCheck
#print axioms Cells.Depth.bothDirections
#print axioms Cells.Depth.edgeBound
#print axioms Cells.Depth.listed
#print axioms Cells.Depth.numbered
#print axioms Cells.Depth.stable
#print axioms Cells.Depth.valueOk
#print axioms Cells.Depth.valueEq
#print axioms Cells.Depth.foldBound
#print axioms Cells.Depth.depthBound
#print axioms Cells.Depth.risingIff
#print axioms Cells.Depth.levelRises
#print axioms Cells.Depth.dominates
#print axioms Cells.Depth.scheduled
#print axioms Cells.Depth.exactDepth
#print axioms Cells.Depth.approved
#print axioms Cells.Depth.acceptedDepth
#print axioms Cells.Depth.sentinel
#print axioms Cells.Depth.update


namespace Cells.Reindex

abbrev Table := List (Nat × Nat)

def seen (t : Table) (i : Nat) := (t.lookup i).isSome
def slot (t : Table) (i : Nat) := (t.lookup i).getD 0
def Live (cs : List Record) (t : Table) (i : Nat) := i < cs.length ∧ seen t i = true
def move (t : Table) (c : Record) := {c with refs := c.refs.map (slot t)}

-- Propagate candidate assignments in source order. Repeated assignments
-- may disagree or zip may truncate. The separate check validates every
-- occurrence against the final assignment, including the entire root list.
def extend (ds : List Record) (t : Table) (p : Record × Nat) : Table :=
  if seen t p.2 then
    match ds[slot t p.2]? with
    | some d => p.1.refs.zip d.refs ++ t
    | none => t
  else t

def infer (cs ds : List Record) (rs ss : List Nat) :=
  cs.zipIdx.foldl (extend ds) (rs.zip ss)

def plain (cs : List Record) :=
  cs.all (fun c => !c.special) &&
  cs.zipIdx.all (fun p => p.1.refs.all (forward p.2 cs.length))

def records (cs ds : List Record) (t : Table) := cs.zipIdx.all fun p =>
  !seen t p.2 ||
    (p.1.refs.all (seen t) && decide (ds[slot t p.2]? = some (move t p.1)))

def active (cs : List Record) (t : Table) := cs.zipIdx.filter (fun p => seen t p.2)
def incoming (cs : List Record) (rs : List Nat) (t : Table) :=
  rs ++ (active cs t).flatMap (fun p => p.1.refs)
def image (cs : List Record) (t : Table) :=
  (active cs t).map (fun p => slot t p.2)

def verify (cs ds : List Record) (rs ss : List Nat) (t : Table) : Bool :=
  let used := incoming cs rs t
  let targets := image cs t
  !rs.isEmpty && plain cs && plain ds &&
    rs.all (fun i => decide (i < cs.length) && seen t i) &&
    decide (rs.map (slot t) = ss) && records cs ds t &&
    (active cs t).all (fun p => used.contains p.2) &&
    ds.zipIdx.all (fun p => targets.contains p.2)

inductive Reach (cs : List Record) (rs : List Nat) : Nat → Prop where
  | root {i} : i ∈ rs → Reach cs rs i
  | edge {i j c} : Reach cs rs i → cs[i]? = some c → j ∈ c.refs → Reach cs rs j

structure Valid (cs ds : List Record) (rs ss : List Nat) (t : Table) : Prop where
  nonempty : rs ≠ []
  src : Depth.Valid cs
  srcPlain : Depth.Plain cs
  dst : Depth.Valid ds
  dstPlain : Depth.Plain ds
  starts : ∀ i ∈ rs, Live cs t i
  roots : rs.map (slot t) = ss
  row : ∀ p ∈ cs.zipIdx, seen t p.2 = true →
    (∀ j ∈ p.1.refs, seen t j = true) ∧ ds[slot t p.2]? = some (move t p.1)
  used : ∀ p ∈ active cs t, p.2 ∈ incoming cs rs t
  onto : ∀ p ∈ ds.zipIdx, p.2 ∈ image cs t

variable {cs ds : List Record} {rs ss : List Nat} {t : Table} {i j : Nat}

theorem plainIff : plain cs = true ↔ Depth.Valid cs ∧ Depth.Plain cs := by
  simp [plain,Depth.Valid,Depth.Plain,forward,and_comm]

theorem validIff : verify cs ds rs ss t = true ↔ Valid cs ds rs ss t := by
  simp only [verify,Bool.and_eq_true,plainIff,List.all_eq_true,decide_eq_true_eq,
    records,Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨ne,⟨v,p⟩⟩,⟨w,q⟩⟩,r⟩,s⟩,rec⟩,u⟩,o⟩
    refine ⟨by simpa using ne,v,p,w,q,r,s,?_,u,o⟩
    intro a ha yes
    exact (rec a ha).resolve_left (by simp [yes])
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨by simpa using h.nonempty,⟨h.src,h.srcPlain⟩⟩,
      ⟨h.dst,h.dstPlain⟩⟩,h.starts⟩,h.roots⟩,?_⟩,h.used⟩,h.onto⟩
    intro a ha
    cases e : seen t a.2
    · exact Or.inl rfl
    exact Or.inr (h.row a ha e)

theorem listed {c : Record} (h : (c,i) ∈ cs.zipIdx) : cs[i]? = some c := by
  obtain ⟨_,le,e⟩ := List.mem_zipIdx h
  simp at le e
  exact List.getElem?_eq_some_iff.mpr ⟨le,e.symm⟩

theorem activeIff {c : Record} :
    (c,i) ∈ active cs t ↔ cs[i]? = some c ∧ Live cs t i := by
  rw [active,List.mem_filter]
  exact ⟨fun ⟨a,b⟩ => ⟨listed a,(List.getElem?_eq_some_iff.mp (listed a)).choose,b⟩,
    fun ⟨a,b⟩ => ⟨Depth.listed a,b.2⟩⟩

theorem assigned (h : Valid cs ds rs ss t) (u : Live cs t i) :
    ∃ c, cs[i]? = some c ∧ ds[slot t i]? = some (move t c) ∧
      ∀ j ∈ c.refs, Live cs t j ∧ i < j := by
  have hi := u.1
  have hc : cs[i]? = some cs[i] := by simp
  obtain ⟨children,eq⟩ := h.row _ (Depth.listed hc) u.2
  refine ⟨_,hc,eq,?_⟩
  intro j hj
  obtain ⟨lt,b⟩ := h.src _ (Depth.listed hc) j hj
  exact ⟨⟨b,children j hj⟩,lt⟩

theorem parent (h : Valid cs ds rs ss t) (u : Live cs t i) :
    i ∈ rs ∨ ∃ j c, j < i ∧ Live cs t j ∧ cs[j]? = some c ∧ i ∈ c.refs := by
  have hi := u.1
  have hc : cs[i]? = some cs[i] := by simp
  have used := h.used _ (activeIff.mpr ⟨hc,u⟩)
  rcases List.mem_append.mp used with r|l
  · exact Or.inl r
  obtain ⟨⟨c,j⟩,a,inRefs⟩ := List.mem_flatMap.mp l
  obtain ⟨e,b⟩ := activeIff.mp a
  exact Or.inr ⟨j,c,(h.src _ (Depth.listed e) _ inRefs).1,b,e,inRefs⟩

theorem reached {i : Nat} (h : Valid cs ds rs ss t) (u : Live cs t i) : Reach cs rs i := by
  rcases parent h u with a | ⟨j,c,lt,b,e,inRefs⟩
  · exact .root a
  exact .edge (reached h b) e inRefs
termination_by i

theorem retained (h : Valid cs ds rs ss t) (u : Reach cs rs i) : Live cs t i := by
  induction u with
  | root r => exact h.starts _ r
  | edge a e hj ih =>
    obtain ⟨c,hc,_,l⟩ := assigned h ih
    rw [e] at hc
    cases hc
    exact (l _ hj).1

theorem liveIff (h : Valid cs ds rs ss t) : Live cs t i ↔ Reach cs rs i :=
  ⟨reached h,retained h⟩

theorem mapped (h : Valid cs ds rs ss t) (u : Reach cs rs i) :
    Reach ds ss (slot t i) := by
  induction u with
  | root r =>
    apply Reach.root
    rw [←h.roots]
    exact List.mem_map_of_mem r
  | edge a e hj ih =>
    obtain ⟨c,hc,d,_⟩ := assigned h (retained h a)
    rw [e] at hc
    cases hc
    exact .edge ih d (List.mem_map_of_mem hj)

theorem preimage (h : Valid cs ds rs ss t) (bound : j < ds.length) :
    ∃ i, Reach cs rs i ∧ slot t i = j := by
  have hc : ds[j]? = some ds[j] := by simp
  obtain ⟨⟨c,i⟩,a,e⟩ := List.mem_map.mp (h.onto _ (Depth.listed hc))
  exact ⟨i,reached h (activeIff.mp a).2,e⟩

theorem noDead (h : Valid cs ds rs ss t) (bound : j < ds.length) :
    Reach ds ss j := by
  obtain ⟨i,u,rfl⟩ := preimage h bound
  exact mapped h u

theorem layout (h : Valid cs ds rs ss t) :
    Roots.Layout cs ds (Live cs t) (slot t) (fun i => cs.length-1-i) := by
  constructor
  intro i u
  obtain ⟨c,hc,d,child⟩ := assigned h u
  refine ⟨c,hc,h.srcPlain c (List.mem_of_getElem? hc),d,?_⟩
  intro j hj
  obtain ⟨b,lt⟩ := child j hj
  have := b.1
  exact ⟨b,by omega⟩

theorem atFuel (v : Depth.Valid cs) (p : Depth.Plain cs) (hash : Roots.Hash)
    (hi : i < cs.length) (k : Nat) :
    Roots.observe hash cs (cs.length+k) i = some (Depth.value cs hash i) := by
  induction k with
  | zero => exact Depth.valueOk v p hash hi
  | succ k ih =>
    rw [←Nat.add_assoc,←ih,Depth.stable v p hash (cs.length+k) hi (by omega)]

theorem observation (h : Valid cs ds rs ss t) (hash : Roots.Hash) (u : Live cs t i) :
    Depth.value cs hash i = Depth.value ds hash (slot t i) := by
  obtain ⟨c,_,d,_⟩ := assigned h u
  have hi := (List.getElem?_eq_some_iff.mp d).choose
  have eq := Roots.equal (layout h) hash (cs.length+ds.length) i u
  rw [atFuel h.src h.srcPlain hash u.1, Nat.add_comm,atFuel h.dst h.dstPlain hash hi] at eq
  exact Option.some.inj eq

theorem ordered (h : Valid cs ds rs ss t) (hash : Roots.Hash) :
    rs.map (Depth.value cs hash) = ss.map (Depth.value ds hash) := by
  rw [←h.roots,List.map_map]
  exact List.map_congr_left (fun a ha => observation h hash (h.starts a ha))

theorem respectsLimit (h : Valid cs ds rs ss t) (b : Nat)
    (ok : Depth.check cs.length b (Depth.graph cs) = true) :
    Depth.check ds.length b (Depth.graph ds) = true := by
  apply (Depth.acceptedDepth h.dst h.dstPlain id b).mpr
  intro j hj
  obtain ⟨i,u,rfl⟩ := preimage h hj
  have keep := retained h u
  have lt := (Depth.acceptedDepth h.src h.srcPlain id b).mp ok i keep.1
  unfold Depth.depth at lt ⊢
  rw [←observation h id keep]
  exact lt

theorem exactLimit (h : Valid cs ds rs ss t) (b : Nat) (hash : Roots.Hash) :
    Depth.check ds.length b (Depth.graph ds) = true ↔
      ∀ i, Reach cs rs i → Depth.depth cs hash i ≤ b := by
  rw [Depth.acceptedDepth h.dst h.dstPlain hash b]
  constructor
  · intro ok i reached
    have u := retained h reached
    obtain ⟨_,_,d,_⟩ := assigned h u
    unfold Depth.depth
    rw [observation h hash u]
    exact ok _ (List.getElem?_eq_some_iff.mp d).choose
  intro ok j hj
  obtain ⟨i,u,rfl⟩ := preimage h hj
  have le := ok i u
  unfold Depth.depth at le ⊢
  rw [←observation h hash (retained h u)]
  exact le

theorem count (h : Valid cs ds rs ss t) : ss.length = rs.length := by
  rw [←h.roots,List.length_map]

theorem bounded (h : Valid cs ds rs ss t) : ds.length ≤ cs.length := by
  have sub : List.range ds.length ⊆ image cs t := by
    intro i hi
    have lt := List.mem_range.mp hi
    have hc : ds[i]? = some ds[i] := by simp
    exact h.onto _ (Depth.listed hc)
  have le := List.Nodup.length_le_of_subset List.nodup_range sub
  rw [List.length_range,image,List.length_map] at le
  exact Nat.le_trans le (by simpa [active] using (
    List.length_filter_le (fun p : Record × Nat => seen t p.2) cs.zipIdx))

theorem rowCost (ds : List Record) (a : Record × Nat) (t : Table) :
    (extend ds t a).length ≤ a.1.refs.length + t.length := by
  unfold extend
  split
  · split <;> simp <;> omega
  simp

theorem walkCost (ds : List Record) (xs : List (Record × Nat)) (t : Table) :
    (xs.foldl (extend ds) t).length ≤ (xs.flatMap Depth.block).length + t.length := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    have step := rowCost ds a t
    specialize ih (extend ds t a)
    have eq : (Depth.block a).length = a.1.refs.length := by simp [Depth.block]
    rw [List.foldl_cons,List.flatMap_cons,List.length_append,eq]
    omega

theorem size (cs ds : List Record) (rs ss : List Nat) (valid : ∀ c ∈ cs, c.refs.length ≤ 4) :
    (infer cs ds rs ss).length ≤ 4*cs.length + rs.length := by
  apply Nat.le_trans (walkCost ds cs.zipIdx (rs.zip ss))
  exact Nat.add_le_add (Depth.edgeBound cs valid) (by simp; omega)

-- Wide.unpack handles generic unindexed bags. This relation compares the
-- decoded rows. It does not certify all header or payload validity rules.
def accepts (src dst : List Nat) : Bool :=
  match Wide.unpack src, Wide.unpack dst with
  | some (rs,cs), some (ss,ds) => verify cs ds rs ss (infer cs ds rs ss)
  | _,_ => false

theorem decoded {src dst : List Nat} (ok : accepts src dst = true) :
    ∃ cs ds rs ss t, Wide.unpack src = some (rs,cs) ∧ Wide.unpack dst = some (ss,ds) ∧
      Valid cs ds rs ss t := by
  unfold accepts at ok
  split at ok
  · exact ⟨_,_,_,_,_,by assumption,by assumption,validIff.mp ok⟩
  · contradiction

def readRoots (hash : Roots.Hash) (bytes : List Nat) :=
  (Wide.unpack bytes).map (fun p => p.1.map (Depth.value p.2 hash))

theorem preserved {src dst : List Nat} (ok : accepts src dst = true) (hash : Roots.Hash) :
    ∃ ys, ys ≠ [] ∧ readRoots hash src = some ys ∧ readRoots hash dst = some ys := by
  obtain ⟨cs,ds,rs,ss,t,a,b,h⟩ := decoded ok
  refine ⟨rs.map (Depth.value cs hash),by simp [h.nonempty],?_,?_⟩
  · simp [readRoots,a]
  simp [readRoots,b,ordered h hash]

theorem packed {w z u v : Nat} (left : Wide.fits w z rs cs) (right : Wide.fits u v ss ds) :
    accepts (Wide.pack w z rs cs) (Wide.pack u v ss ds) =
      verify cs ds rs ss (infer cs ds rs ss) := by
  simp [accepts,Wide.roundtrip _ _ _ _ left,Wide.roundtrip _ _ _ _ right]

theorem noSplit (h : Valid cs ds rs ss t) (a b : Nat) (r : rs[a]? = rs[b]?) :
    ss[a]? = ss[b]? := by
  rw [←h.roots,List.getElem?_map,List.getElem?_map,r]

theorem rootOrder (h : Valid cs ds rs ss t) (a : Nat) (e : rs[a]? = some i) :
    ss[a]? = some (slot t i) := by
  rw [←h.roots,List.getElem?_map,e]
  rfl

theorem merged (h : Valid cs ds rs ss t) (a : Reach cs rs i) (b : Reach cs rs j)
    (eq : slot t i = slot t j) (hash : Roots.Hash) :
    Depth.value cs hash i = Depth.value cs hash j := by
  rw [observation h hash (retained h a),observation h hash (retained h b),eq]

theorem compose {es : List Record} {us : List Nat} {u : Table}
    (h : Valid cs ds rs ss t) (k : Valid ds es ss us u) (a : Reach cs rs i)
    (hash : Roots.Hash) :
    Reach es us (slot u (slot t i)) ∧
      Depth.value cs hash i = Depth.value es hash (slot u (slot t i)) := by
  have next := mapped h a
  exact ⟨mapped k next,(observation h hash (retained h a)).trans
    (observation k hash (retained k next))⟩

end Cells.Reindex

#print axioms Cells.Reindex.plainIff
#print axioms Cells.Reindex.validIff
#print axioms Cells.Reindex.listed
#print axioms Cells.Reindex.activeIff
#print axioms Cells.Reindex.assigned
#print axioms Cells.Reindex.parent
#print axioms Cells.Reindex.reached
#print axioms Cells.Reindex.retained
#print axioms Cells.Reindex.liveIff
#print axioms Cells.Reindex.mapped
#print axioms Cells.Reindex.preimage
#print axioms Cells.Reindex.noDead
#print axioms Cells.Reindex.layout
#print axioms Cells.Reindex.atFuel
#print axioms Cells.Reindex.observation
#print axioms Cells.Reindex.ordered
#print axioms Cells.Reindex.respectsLimit
#print axioms Cells.Reindex.exactLimit
#print axioms Cells.Reindex.count
#print axioms Cells.Reindex.bounded
#print axioms Cells.Reindex.rowCost
#print axioms Cells.Reindex.walkCost
#print axioms Cells.Reindex.size
#print axioms Cells.Reindex.decoded
#print axioms Cells.Reindex.preserved
#print axioms Cells.Reindex.packed
#print axioms Cells.Reindex.noSplit
#print axioms Cells.Reindex.rootOrder
#print axioms Cells.Reindex.merged
#print axioms Cells.Reindex.compose

namespace Cells.Inverse
open Wide

def Bytes (bs : List Nat) := ∀ b ∈ bs, b < 256

variable {w z x n : Nat} {bs rest xs rs : List Nat} {cs : List Record}

theorem dropBytes (data : Bytes bs) (k : Nat) : Bytes (bs.drop k) :=
  fun _ h => data _ (List.mem_of_mem_drop h)

theorem wordRead (data : Bytes bs) (ok : consume w bs = some (x,rest)) :
    x < 256^w ∧ bs = emit w x ++ rest ∧ Bytes rest := by
  induction w generalizing x rest with
  | zero =>
    simp [consume] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa [emit] using data
  | succ w ih =>
    rw [consume] at ok
    cases h : consume w bs with
    | none => simp [h] at ok
    | some p =>
      obtain ⟨hi,tail⟩ := p
      cases tail with
      | nil => simp [h] at ok
      | cons b tail =>
        simp [h] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨bound,eq,bytes⟩ := ih h
        simp [Bytes] at bytes
        have div : (hi*256+b)/256 = hi := by omega
        have rem : (hi*256+b)%256 = b := by omega
        exact ⟨by rw [Nat.pow_succ]; omega, by simp [emit,div,rem,eq], bytes.2⟩

theorem listRead (data : Bytes bs) (ok : takeMany w n bs = some (xs,rest)) :
    xs.length = n ∧ (∀ x ∈ xs, x < 256^w) ∧ bs = many w xs ++ rest ∧ Bytes rest := by
  induction n generalizing xs bs with
  | zero =>
    simp [takeMany] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa [many] using data
  | succ n ih =>
    rw [takeMany] at ok
    obtain ⟨⟨a,t⟩,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨as,u⟩,hu,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨bound,eq,bytes⟩ := wordRead data ha
    obtain ⟨len,all,eq',bytes'⟩ := ih bytes hu
    simp [many] at eq'
    simp [many,len,bound,eq,eq',bytes']
    exact all

theorem recordRead {c : Record} (data : Bytes bs) (ok : Wide.read w bs = some (c,rest)) :
    valid w c ∧ bs = wire w c ++ rest ∧ Bytes rest := by
  match bs with
  | [] | [_] => simp [Wide.read] at ok
  | a::b::tail =>
    rw [Wide.read] at ok
    dsimp only at ok
    split at ok
    · contradiction
    next guard =>
      obtain ⟨⟨refs,u⟩,h,ok⟩ := Option.bind_eq_some_iff.mp ok
      simp at ok
      obtain ⟨rfl,rfl⟩ := ok
      have td : Bytes tail := dropBytes data 2
      obtain ⟨len,all,eq,bytes⟩ := listRead (dropBytes td _) h
      have plen : (tail.take ((b+1)/2)).length = (b+1)/2 := by
        rw [List.length_take,Nat.min_eq_left (by omega)]
      have tag : (decide (8 ≤ a)).toNat*8+a%8 = a := by
        by_cases p : 8 ≤ a <;> simp [p] <;> omega
      have size : 2*((b+1)/2)-(decide (b%2=1)).toNat = b := by
        by_cases p : b%2=1 <;> simp [p] <;> omega
      refine ⟨⟨?_,all⟩,?_,bytes⟩
      · simp only [Record.valid,plen,len,size,decide_eq_true_eq]
        exact ⟨by omega,by omega,by omega,fun _ m => td _ (List.mem_of_mem_take m)⟩
      · simp only [wire,len,tag,plen,size,List.cons_append,List.append_assoc,← eq,
          List.take_append_drop]

theorem scanRead (data : Bytes bs) (ok : Wide.scan w n bs = some (cs,rest)) :
    cs.length = n ∧ (∀ c ∈ cs, valid w c) ∧ bs = cs.flatMap (wire w) ++ rest ∧ Bytes rest := by
  induction n generalizing cs bs with
  | zero =>
    simp [Wide.scan] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa using data
  | succ n ih =>
    rw [Wide.scan] at ok
    obtain ⟨⟨a,t⟩,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨as,u⟩,hu,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨bound,eq,bytes⟩ := recordRead data ha
    obtain ⟨len,all,eq',bytes'⟩ := ih bytes hu
    simp [len,bound,eq,eq',bytes']
    exact all

def Prefix (w z : Nat) (raw : List Nat) := raw[4]? = some w ∧ raw[5]? = some z

theorem unpackRead (data : Bytes bs) (ok : Wide.unpack bs = some (rs,cs)) :
    ∃ w z, Prefix w z bs ∧ fits w z rs cs ∧ bs = Wide.pack w z rs cs := by
  unfold Wide.unpack at ok
  split at ok
  · rename_i w z t
    split at ok
    · contradiction
    next widths =>
      obtain ⟨⟨n,b1⟩,h1,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨r,b2⟩,h2,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨a,b3⟩,h3,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨size,b4⟩,h4,ok⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at ok
      split at ok
      · contradiction
      next guard =>
        obtain ⟨⟨roots,b5⟩,h5,ok⟩ := Option.bind_eq_some_iff.mp ok
        dsimp only at ok
        split at ok
        · contradiction
        next length =>
          obtain ⟨⟨cells,last⟩,h6,ok⟩ := Option.bind_eq_some_iff.mp ok
          dsimp only at ok
          split at ok
          next empty =>
            simp at ok empty
            obtain ⟨rfl,rfl⟩ := ok
            subst last
            have td : Bytes t := dropBytes data 6
            obtain ⟨nf,e1,d1⟩ := wordRead td h1
            obtain ⟨rf,e2,d2⟩ := wordRead d1 h2
            obtain ⟨_,e3,d3⟩ := wordRead d2 h3
            obtain ⟨sf,e4,d4⟩ := wordRead d3 h4
            obtain ⟨rl,rv,e5,d5⟩ := listRead d4 h5
            obtain ⟨nl,nv,e6,_⟩ := scanRead d5 h6
            simp only [List.append_nil] at e6
            have az : a = 0 := by omega
            have sl : (cells.flatMap (wire w)).length = size := by rw [← e6]; omega
            refine ⟨w,z,⟨rfl,rfl⟩,⟨by omega,by omega,by omega,by omega,by omega,
              by omega,by omega,rv,nv⟩,?_⟩
            simp [Wide.pack,e1,e2,e3,e4,e5,e6,az,rl,nl,sl]
          · contradiction
  · contradiction

theorem plainIff (data : Bytes bs) (head : Prefix w z bs) :
    Wide.unpack bs = some (rs,cs) ↔ fits w z rs cs ∧ bs = Wide.pack w z rs cs := by
  constructor
  · intro h
    obtain ⟨u,v,h',fit,eq⟩ := unpackRead data h
    obtain ⟨rfl,rfl⟩ : w = u ∧ z = v :=
      ⟨Option.some.inj (head.1.symm.trans h'.1), Option.some.inj (head.2.symm.trans h'.2)⟩
    exact ⟨fit,eq⟩
  · rintro ⟨fit,rfl⟩
    exact Wide.roundtrip _ _ _ _ fit

def Widths (w z : Nat) := 0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8

theorem candidateFit {idx : Bool} (data : Bytes bs) (widths : Widths w z)
    (ok : Frame.candidate idx w z bs = some (rs,cs)) : fits w z rs cs := by
  unfold Frame.candidate at ok
  obtain ⟨⟨n,b1⟩,h1,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,b2⟩,h2,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,b3⟩,h3,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨size,b4⟩,h4,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · contradiction
  obtain ⟨⟨roots,b5⟩,h5,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  generalize (if idx then n*z else 0) = skip at ok
  split at ok
  · contradiction
  obtain ⟨⟨cells,last⟩,h6,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  next length =>
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨nf,_,d1⟩ := wordRead (dropBytes data 6) h1
    obtain ⟨rf,_,d2⟩ := wordRead d1 h2
    obtain ⟨_,_,d3⟩ := wordRead d2 h3
    obtain ⟨sf,_,d4⟩ := wordRead d3 h4
    obtain ⟨rl,rv,_,d5⟩ := listRead d4 h5
    obtain ⟨nl,nv,e6,_⟩ := scanRead (dropBytes d5 _) h6
    rw [e6,List.length_append] at length
    obtain ⟨p,q,s,t⟩ := widths
    exact ⟨p,q,s,t,by omega,by omega,by omega,rv,nv⟩
  · contradiction

theorem frameIff {idx crc : Bool} (data : Bytes bs) (widths : Widths w z) :
    Frame.parse idx crc w z bs = some (rs,cs) ↔
      fits w z rs cs ∧ Frame.frame idx crc w z rs cs = bs := by
  constructor
  · intro ok
    refine ⟨?_, Frame.exactFrame _ _ _ _ _ _ _ ok⟩
    unfold Frame.parse at ok
    split at ok
    · split at ok
      · simp at ok; obtain ⟨rfl,rfl⟩ := ok
        apply candidateFit (idx := idx) data widths
        assumption
      · contradiction
    · contradiction
  · rintro ⟨fit,rfl⟩
    exact Frame.roundtrip _ _ _ _ _ _ fit

theorem cacheIff {crc : Bool} (data : Bytes bs) (widths : Widths w z) :
    Cache.parse crc w z bs = some (rs,cs) ↔
      fits w z rs cs ∧ Cache.frame crc w z rs cs = bs ∧
      ∀ x ∈ Cache.table w rs cs, x < 256^z := by
  constructor
  · intro ok
    refine ⟨?_,Cache.exactFrame _ _ _ _ _ _ ok⟩
    unfold Cache.parse at ok
    obtain ⟨⟨a,b⟩,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp at ok
    obtain ⟨_,rfl,rfl⟩ := ok
    exact candidateFit data widths h
  · rintro ⟨fit,rfl,bound⟩
    exact Cache.roundtrip _ _ _ _ _ fit bound

theorem plainFrame (w z : Nat) (rs : List Nat) (cs : List Record) :
    Frame.frame false false w z rs cs = Wide.pack w z rs cs := by
  simp [Frame.frame,Frame.flag,Wide.pack]

theorem sameReaders (data : Bytes bs) (widths : Widths w z) (head : Prefix w z bs) :
    Wide.unpack bs = Frame.parse false false w z bs := by
  have eq : ∀ rs cs, Wide.unpack bs = some (rs,cs) ↔
      Frame.parse false false w z bs = some (rs,cs) := by
    intro rs cs
    rw [plainIff data head,frameIff data widths,plainFrame,eq_comm (a := bs)]
  cases left : Wide.unpack bs with
  | some pair => exact ((eq _ _).mp left).symm
  | none =>
    cases right : Frame.parse false false w z bs with
    | none => rfl
    | some pair => exact left.symm.trans ((eq _ _).mpr right)

theorem byteReaders (raw : List UInt8) (widths : Widths w z)
    (head : Prefix w z (raw.map UInt8.toNat)) :
    Wide.unpack (raw.map UInt8.toNat) = Frame.parse false false w z (raw.map UInt8.toNat) := by
  apply sameReaders _ widths head
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact b.toNat_lt

def Witness (raw rs : List Nat) (cs : List Record) :=
  ∃ w z, fits w z rs cs ∧ raw = Wide.pack w z rs cs ∧
    Frame.parse false false w z raw = some (rs,cs)

theorem witness (data : Bytes bs) (ok : Wide.unpack bs = some (rs,cs)) :
    Witness bs rs cs := by
  obtain ⟨w,z,_,fit,eq⟩ := unpackRead data ok
  exact ⟨w,z,fit,eq,(frameIff data ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1⟩).mpr
    ⟨fit,(plainFrame w z rs cs).trans eq.symm⟩⟩

theorem reindex {src dst : List Nat} (left : Bytes src) (right : Bytes dst)
    (ok : Reindex.accepts src dst = true) :
    ∃ cs ds rs ss t, Witness src rs cs ∧ Witness dst ss ds ∧ Reindex.Valid cs ds rs ss t := by
  obtain ⟨cs,ds,rs,ss,t,a,b,h⟩ := Reindex.decoded ok
  exact ⟨cs,ds,rs,ss,t,witness left a,witness right b,h⟩

end Cells.Inverse

#print axioms Cells.Inverse.dropBytes
#print axioms Cells.Inverse.wordRead
#print axioms Cells.Inverse.listRead
#print axioms Cells.Inverse.recordRead
#print axioms Cells.Inverse.scanRead
#print axioms Cells.Inverse.unpackRead
#print axioms Cells.Inverse.plainIff
#print axioms Cells.Inverse.candidateFit
#print axioms Cells.Inverse.frameIff
#print axioms Cells.Inverse.cacheIff
#print axioms Cells.Inverse.plainFrame
#print axioms Cells.Inverse.sameReaders
#print axioms Cells.Inverse.byteReaders
#print axioms Cells.Inverse.witness
#print axioms Cells.Inverse.reindex

namespace Cells.Graph

-- A reverse scan stores the depth of record j at position n-1-j.
-- Only forward references are read after the structural check.
def height (n : Nat) (a : Array Nat) (c : Record) :=
  (c.refs.map fun j => a[n-1-j]?.getD 0 + 1).foldl max 0

def extend (n b : Nat) (state : Option (Array Nat)) (c : Record) := do
  let a ← state
  let d := height n a c
  if d ≤ b then some (a.push d) else none

def scan (n b : Nat) (cs : List Record) :=
  cs.reverse.foldl (extend n b) (some #[])

def suffixBound (cs : List Record) (b : Nat) := (scan cs.length b cs).isSome

variable {cs ds : List Record} {c : Record} {i j b : Nat} {a : Array Nat}
  {hash : Roots.Hash} {rs ss : List Nat} {t : Reindex.Table}

def Snapshot (cs : List Record) (hash : Roots.Hash) (i : Nat) (a : Array Nat) :=
  a.size = cs.length-i ∧ ∀ j, i ≤ j → j < cs.length →
    a[cs.length-1-j]? = some (Depth.depth cs hash j)

def Bounded (cs : List Record) (hash : Roots.Hash) (i b : Nat) :=
  ∀ j, i ≤ j → j < cs.length → Depth.depth cs hash j ≤ b

theorem slot (v : Depth.Valid cs) (hc : cs[i]? = some c)
    (s : Snapshot cs hash (i+1) a) (ref : j ∈ c.refs) :
    cs.length-1-j < a.size ∧ a[cs.length-1-j]? = some (Depth.depth cs hash j) := by
  obtain ⟨lt,hi⟩ := v _ (Depth.listed hc) j ref
  change i < j at lt
  exact ⟨by rw [s.1]; omega,s.2 _ lt hi⟩

theorem heightEq (v : Depth.Valid cs) (p : Depth.Plain cs) (hc : cs[i]? = some c)
    (s : Snapshot cs hash (i+1) a) : height cs.length a c = Depth.depth cs hash i := by
  have eq : ∀ k, height cs.length a c ≤ k ↔ Depth.depth cs hash i ≤ k := by
    intro k
    rw [Depth.depthBound v p hash hc,height,Depth.foldBound]
    simp only [Nat.zero_le,true_and,List.mem_map]
    constructor
    · intro h j hj
      have le := h _ ⟨j,hj,rfl⟩
      rw [(slot v hc s hj).2] at le
      exact le
    · rintro h _ ⟨j,hj,rfl⟩
      rw [(slot v hc s hj).2]
      exact h j hj
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))

theorem push (hi : i < cs.length) (s : Snapshot cs hash (i+1) a) :
    Snapshot cs hash i (a.push (Depth.depth cs hash i)) := by
  obtain ⟨size,h⟩ := s
  refine ⟨by rw [Array.size_push]; omega,?_⟩
  intro j lo top
  rw [Array.getElem?_push]
  split
  · rw [show j = i by omega]
  · exact h _ (by omega) top

theorem scanCons (n b : Nat) (c : Record) (cs : List Record) :
    scan n b (c::cs) = extend n b (scan n b cs) c := by
  simp [scan,List.foldl_append]

theorem boundedCons (hi : i < cs.length) :
    Bounded cs hash i b ↔ Depth.depth cs hash i ≤ b ∧ Bounded cs hash (i+1) b := by
  constructor
  · exact fun h => ⟨h i (Nat.le_refl i) hi,fun j lo => h j (by omega)⟩
  rintro ⟨x,h⟩ j lo top
  by_cases e : i = j
  · exact e ▸ x
  exact h j (by omega) top

theorem suffix (v : Depth.Valid cs) (p : Depth.Plain cs) (hash : Roots.Hash) (b : Nat)
    (tail : List Record) (eq : cs.drop i = tail) :
    match scan cs.length b tail with
    | none => ¬ Bounded cs hash i b
    | some a => Bounded cs hash i b ∧ Snapshot cs hash i a := by
  induction tail generalizing i with
  | nil =>
    have le : cs.length ≤ i := by simpa using eq
    exact ⟨fun _ _ _ => by omega,by simp [Snapshot,Nat.sub_eq_zero_of_le le]; omega⟩
  | cons c tail ih =>
    have hc : cs[i]? = some c := by
      have h := congrArg (fun l => l[0]?) eq
      simpa using h
    have hi := (List.getElem?_eq_some_iff.mp hc).choose
    have h := ih (i := i+1) (by rw [←List.drop_drop,eq]; rfl)
    rw [scanCons]
    cases e : scan cs.length b tail with
    | none =>
      rw [e] at h
      exact fun ok => h ((boundedCons hi).mp ok).2
    | some a =>
      rw [e] at h
      obtain ⟨bound,snap⟩ := h
      simp only [extend,Option.bind_eq_bind,Option.bind_some,heightEq v p hc snap]
      by_cases good : Depth.depth cs hash i ≤ b
      · rw [ite_eq_left good]
        exact ⟨(boundedCons hi).mpr ⟨good,bound⟩,push hi snap⟩
      · rw [ite_eq_right good]
        exact fun ok => good ((boundedCons hi).mp ok).1

theorem suffixIff (v : Depth.Valid cs) (p : Depth.Plain cs) (hash : Roots.Hash) (b : Nat) :
    suffixBound cs b = true ↔ ∀ j, j < cs.length → Depth.depth cs hash j ≤ b := by
  have h := suffix v p hash b cs (i := 0) rfl
  unfold suffixBound
  cases e : scan cs.length b cs with
  | none =>
    rw [e] at h
    simpa [Bounded] using h
  | some a =>
    rw [e] at h
    simpa [Bounded] using h.1

theorem scans (v : Depth.Valid cs) (p : Depth.Plain cs) (b : Nat) :
    Depth.check cs.length b (Depth.graph cs) = suffixBound cs b ∧
    Depth.check cs.length b (Depth.dual (Depth.graph cs)) = suffixBound cs b := by
  have f : (cs.zipIdx.all fun a => a.1.refs.all (forward a.2 cs.length)) = true := by
    simpa [forward,Depth.Valid] using v
  rw [←Depth.bothDirections cs b f,and_self,Bool.eq_iff_iff,
    Depth.acceptedDepth v p id b,suffixIff v p id b]

def complete (c : Record) := !c.odd || (c.payload.getLast?.getD 0) % 128 != 0

def structural (table : List Nat) (cs : List Record) : Bool :=
  (table.isEmpty || table.length == 34*cs.length) && !cs.isEmpty && cs.zipIdx.all (fun (c,i) =>
    c.layout && childrenMatch table c &&
    c.refs.all (forward i cs.length) && complete c)

def rooted (rs : List Nat) (cs : List Record) := !rs.isEmpty && rs.all (· < cs.length)

-- none records an internal disagreement, separate from a refused graph.
def validGraph (table : List Nat) (cs : List Record) (b : Nat) : Option Bool :=
  if structural table cs then
    let es := Depth.graph cs
    let f := Depth.check cs.length b es
    let r := Depth.check cs.length b (Depth.dual es)
    if f == r && f == suffixBound cs b then some f else none
  else some false

def judge (rs : List Nat) (cs : List Record) (b : Nat) :=
  if rooted rs cs then validGraph [] cs b else some false

theorem structuralIff (v : Depth.Valid cs) (p : Depth.Plain cs) :
    structural [] cs = true ↔ cs ≠ [] ∧ ∀ c ∈ cs, complete c = true := by
  simp only [structural,List.isEmpty_nil,Bool.true_or,Bool.true_and,Bool.and_eq_true,
    Bool.not_eq_true',show cs.isEmpty = false ↔ cs ≠ [] by simp,List.all_eq_true]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (h _ (Depth.listed (i := i) (c := cs[i]) (by simp))).2
  · rintro h ⟨c,i⟩ hc
    have m := List.mem_of_getElem? (Reindex.listed hc)
    exact ⟨⟨⟨by simp [Record.layout,p c m],by simp [childrenMatch,p c m]⟩,
        fun j hj => decide_eq_true (v _ hc j hj)⟩,h c m⟩

theorem noDisagreement (v : Depth.Valid cs) (p : Depth.Plain cs) (b : Nat) (table : List Nat) :
    validGraph table cs b = some (structural table cs && suffixBound cs b) := by
  obtain ⟨f,r⟩ := scans v p b
  simp only [validGraph,f,r]
  cases structural table cs <;> simp

theorem rootedIff : rooted rs cs = true ↔ rs ≠ [] ∧ ∀ i ∈ rs, i < cs.length := by
  simp [rooted]

theorem rootedNonempty (ok : rooted rs cs = true) : cs ≠ [] := by
  obtain ⟨ne,h⟩ := rootedIff.mp ok
  cases rs with
  | nil => contradiction
  | cons i rs =>
    have hi := h i (by simp)
    intro eq
    simp [eq] at hi

theorem judgeIff (v : Depth.Valid cs) (p : Depth.Plain cs) (ok : rooted rs cs = true)
    (hash : Roots.Hash) (b : Nat) :
    judge rs cs b = some true ↔
    (∀ c ∈ cs, complete c = true) ∧ ∀ i, i < cs.length → Depth.depth cs hash i ≤ b := by
  simp [judge,ok,noDisagreement v p,Bool.and_eq_true,structuralIff v p,rootedNonempty ok,
    suffixIff v p hash]

theorem sourceRoots (h : Reindex.Valid cs ds rs ss t) : rooted rs cs = true :=
  rootedIff.mpr ⟨h.nonempty,fun i hi => (h.starts i hi).1⟩

theorem targetRoots (h : Reindex.Valid cs ds rs ss t) : rooted ss ds = true := by
  rw [rootedIff,←h.roots]
  refine ⟨by simp [h.nonempty],?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨_,_,a,_⟩ := Reindex.assigned h (h.starts _ hi)
  exact (List.getElem?_eq_some_iff.mp a).choose

def Good (cs : List Record) (hash : Roots.Hash) (b i : Nat) :=
  (∀ c, cs[i]? = some c → complete c = true) ∧ Depth.depth cs hash i ≤ b

theorem allGood (v : Depth.Valid cs) (p : Depth.Plain cs) (ok : rooted rs cs = true)
    (hash : Roots.Hash) (b : Nat) :
    judge rs cs b = some true ↔ ∀ i, i < cs.length → Good cs hash b i := by
  rw [judgeIff v p ok hash]
  constructor
  · rintro ⟨a,d⟩ i hi
    exact ⟨fun c hc => a c (List.mem_of_getElem? hc),d i hi⟩
  intro good
  refine ⟨?_,fun i hi => (good i hi).2⟩
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  exact (good i hi).1 _ (by simp)

theorem mappedGood (h : Reindex.Valid cs ds rs ss t) (live : Reindex.Live cs t i)
    (hash : Roots.Hash) (b : Nat) :
    Good cs hash b i ↔ Good ds hash b (Reindex.slot t i) := by
  obtain ⟨c,hc,hd,_⟩ := Reindex.assigned h live
  simp [Good,hc,hd,Depth.depth,Reindex.observation h hash live,complete,Reindex.move]

theorem exact (h : Reindex.Valid cs ds rs ss t) (hash : Roots.Hash) (b : Nat) :
    judge ss ds b = some true ↔ ∀ i, Reindex.Reach cs rs i → Good cs hash b i := by
  rw [allGood h.dst h.dstPlain (targetRoots h) hash]
  constructor
  · intro ok i reach
    have live := Reindex.retained h reach
    obtain ⟨_,_,hd,_⟩ := Reindex.assigned h live
    exact (mappedGood h live hash b).mpr (ok _ (List.getElem?_eq_some_iff.mp hd).choose)
  intro ok j hj
  obtain ⟨i,reach,rfl⟩ := Reindex.preimage h hj
  exact (mappedGood h (Reindex.retained h reach) hash b).mp (ok _ reach)

theorem preserves (h : Reindex.Valid cs ds rs ss t) (ok : judge rs cs b = some true) :
    judge ss ds b = some true := by
  apply (exact h id b).mpr
  intro i reach
  exact (allGood h.src h.srcPlain (sourceRoots h) id b).mp ok i (Reindex.retained h reach).1

theorem allReachable (h : Reindex.Valid cs ds rs ss t)
    (all : ∀ i, i < cs.length → Reindex.Reach cs rs i) (b : Nat) :
    judge rs cs b = judge ss ds b := by
  have eq : judge rs cs b = some true ↔ judge ss ds b = some true := by
    refine ⟨preserves h,fun ok => ?_⟩
    apply (allGood h.src h.srcPlain (sourceRoots h) id b).mpr
    intro i hi
    exact (exact h id b).mp ok _ (all i hi)
  simp only [judge,sourceRoots h,targetRoots h,ite_true,noDisagreement h.src h.srcPlain,
    noDisagreement h.dst h.dstPlain,Option.some.injEq] at eq ⊢
  exact Bool.eq_iff_iff.mpr eq

-- Plain reader on the width bytes recovered by the inverse theorem.
def read (b : Nat) (raw : List Nat) : Option (List Nat × List Record) := do
  let w ← raw[4]?
  let z ← raw[5]?
  if w = 0 ∨ w > 4 ∨ z = 0 ∨ z > 8 then none else
    let (roots,cells) ← Frame.parse false false w z raw
    if judge roots cells b = some true then some (roots,cells) else none

theorem afterDecode {raw : List Nat} (bytes : Inverse.Bytes raw)
    (ok : Wide.unpack raw = some (rs,cs)) (b : Nat) :
    read b raw = if judge rs cs b = some true then some (rs,cs) else none := by
  obtain ⟨w,z,⟨hw,hz⟩,fit,eq⟩ := Inverse.unpackRead bytes ok
  have h : Frame.parse false false w z raw = some (rs,cs) := by
    rw [eq,←Inverse.plainFrame,Frame.roundtrip _ _ _ _ _ _ fit]
  obtain ⟨l,u,m,v,_⟩ := fit
  simp [read,hw,hz,show w ≠ 0 by omega,show ¬4 < w by omega,show z ≠ 0 by omega,
    show ¬8 < z by omega,h]

theorem acceptsIff {raw : List Nat} (bytes : Inverse.Bytes raw)
    (ok : Wide.unpack raw = some (rs,cs)) (b : Nat) :
    (read b raw).isSome = true ↔ judge rs cs b = some true := by
  rw [afterDecode bytes ok]
  split <;> simp_all

theorem targetIff {src dst : List Nat} (right : Inverse.Bytes dst)
    (ok : Reindex.accepts src dst = true) (hash : Roots.Hash) (b : Nat) :
    ∃ rs cs, Wide.unpack src = some (rs,cs) ∧
      ((read b dst).isSome = true ↔ ∀ i, Reindex.Reach cs rs i → Good cs hash b i) := by
  obtain ⟨cs,ds,rs,ss,t,a,d,h⟩ := Reindex.decoded ok
  exact ⟨rs,cs,a,(acceptsIff right d b).trans (exact h hash b)⟩

theorem transferred {src dst : List Nat} (left : Inverse.Bytes src) (right : Inverse.Bytes dst)
    (ok : Reindex.accepts src dst = true) (accepted : (read b src).isSome = true)
    (hash : Roots.Hash) :
    ∃ rs cs ss ds, read b src = some (rs,cs) ∧ read b dst = some (ss,ds) ∧
      rs.map (Depth.value cs hash) = ss.map (Depth.value ds hash) := by
  obtain ⟨cs,ds,rs,ss,t,a,d,h⟩ := Reindex.decoded ok
  have yes := (acceptsIff left a b).mp accepted
  exact ⟨rs,cs,ss,ds,by rw [afterDecode left a,ite_eq_left yes],
    by rw [afterDecode right d,ite_eq_left (preserves h yes)],Reindex.ordered h hash⟩

end Cells.Graph

#print axioms Cells.Graph.slot
#print axioms Cells.Graph.heightEq
#print axioms Cells.Graph.push
#print axioms Cells.Graph.scanCons
#print axioms Cells.Graph.boundedCons
#print axioms Cells.Graph.suffix
#print axioms Cells.Graph.suffixIff
#print axioms Cells.Graph.scans
#print axioms Cells.Graph.structuralIff
#print axioms Cells.Graph.noDisagreement
#print axioms Cells.Graph.rootedIff
#print axioms Cells.Graph.rootedNonempty
#print axioms Cells.Graph.judgeIff
#print axioms Cells.Graph.sourceRoots
#print axioms Cells.Graph.targetRoots
#print axioms Cells.Graph.allGood
#print axioms Cells.Graph.mappedGood
#print axioms Cells.Graph.exact
#print axioms Cells.Graph.preserves
#print axioms Cells.Graph.allReachable
#print axioms Cells.Graph.afterDecode
#print axioms Cells.Graph.acceptsIff
#print axioms Cells.Graph.targetIff
#print axioms Cells.Graph.transferred

namespace Cells.Payload

-- Last-byte observations. Widths count bytes in the payload only.
def zeros : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 = 0 then 1 + zeros n (x/2) else 0

def count (d : Nat) := (d >>> 1) + (d &&& 1)
def finalByte (xs : List Nat) := xs.getLast?.getD 0

-- char promoted to int, then passed to a 32-bit unsigned count.
def promoted (x : Nat) := if x < 128 then x else x + 4294967040

def cpp (d x : Nat) :=
  if (d &&& 1) ≠ 0 then
    if (x &&& 127) = 0 then none
    else some ((count d - 1)*8 + 7 - zeros 32 (promoted x))
  else some (count d * 8)

-- The reverse loop in find_tag scans only until the first nonzero byte.
def find (bits : Nat) : List Nat → Nat
  | [] => bits
  | x::xs => if x = 0 then find (bits-8) xs else bits-(1+zeros 8 x)

def rust (d : Nat) (xs : List Nat) :=
  if (d &&& 1) ≠ 0 ∧ xs.length > 0 ∧ (finalByte xs &&& 127) = 0 then none
  else if (d &&& 1) = 0 then some ((d >>> 1)*8)
  else some (find (xs.length*8) xs.reverse)

def descriptor (bits : Nat) := 2*(bits/8) + if bits%8 = 0 then 0 else 1

def decode (d x : Nat) :=
  if d%2 = 0 then some (d/2*8)
  else if x%128 = 0 then none
  else some (d/2*8 + (7-zeros 8 x))

variable {x d n bits : Nat} {xs : List Nat} {c : Record}

theorem halves (d : Nat) :
    d >>> 1 = d/2 ∧ (d &&& 1) = d%2 ∧ count d = (d+1)/2 := by
  have a : d >>> 1 = d/2 := Nat.shiftRight_eq_div_pow d 1
  have b : (d &&& 1) = d%2 := Nat.and_two_pow_sub_one_eq_mod d 1
  exact ⟨a,b,by unfold count; rw [a,b]; omega⟩

theorem mask (x : Nat) : (x &&& 127) = x%128 := Nat.and_two_pow_sub_one_eq_mod x 7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem marker (h : x < 256) (ok : x%128 ≠ 0) :
    zeros 8 x < 7 ∧ zeros 32 (promoted x) = zeros 8 x ∧
      x % (2^(zeros 8 x + 1)) = 2^(zeros 8 x) := by
  have all : ∀ y : Fin 256, y.val%128 ≠ 0 → zeros 8 y.val < 7 ∧
      zeros 32 (promoted y.val) = zeros 8 y.val ∧
      y.val % (2^(zeros 8 y.val + 1)) = 2^(zeros 8 y.val) := by decide
  exact all ⟨x,h⟩ ok

theorem cppEq (hx : x < 256) : cpp d x = decode d x := by
  obtain ⟨_,flag,len⟩ := halves d
  unfold cpp decode
  rw [len,flag,mask x]
  by_cases even : d%2 = 0
  · simp [even,show (d+1)/2 = d/2 by omega]
  by_cases bad : x%128 = 0
  · simp [even,bad]
  obtain ⟨_,eq,_⟩ := marker hx bad
  simp [even,bad,eq]
  omega

theorem last (h : xs.length > 0) : ∃ ys, xs = ys ++ [finalByte xs] := by
  have ne : xs ≠ [] := by intro eq; simp [eq] at h
  apply List.getLast?_eq_some_iff.mp
  simp [finalByte,List.getLast?_eq_some_getLast ne]

theorem rustEq (hx : finalByte xs < 256) (len : xs.length = (d+1)/2) :
    rust d xs = decode d (finalByte xs) := by
  obtain ⟨hi,flag,_⟩ := halves d
  unfold rust decode
  rw [hi,flag]
  by_cases even : d%2 = 0
  · simp [even]
  have pos : xs.length > 0 := by omega
  obtain ⟨ys,eq⟩ := last pos
  rw [mask]
  by_cases bad : finalByte xs%128 = 0
  · simp [even,bad,pos]
  have lt := (marker hx bad).1
  have nz : finalByte xs ≠ 0 := by omega
  have rev : xs.reverse = finalByte xs :: ys.reverse := by
    simpa using congrArg List.reverse eq
  simp [even,bad,rev,find,nz]
  omega

theorem byteBound (bytes : Inverse.Bytes xs) : finalByte xs < 256 := by
  by_cases e : xs = []
  · simp [e,finalByte]
  simpa [finalByte,List.getLast?_eq_some_getLast e] using bytes _ (List.getLast_mem e)

theorem readers (bytes : Inverse.Bytes xs) (len : xs.length = count d) :
    rust d xs = cpp d (finalByte xs) := by
  rw [cppEq (byteBound bytes),rustEq (byteBound bytes) (len.trans (halves d).2.2)]

theorem refused : decode d x = none ↔ d%2 = 1 ∧ x%128 = 0 := by
  unfold decode
  split
  · simp; omega
  split <;> simp <;> omega

theorem range (hd : d < 256) (hx : x < 256) (ok : decode d x = some bits) :
    bits < 1024 ∧ descriptor bits = d ∧ (bits+7)/8 = count d := by
  rw [(halves d).2.2]
  unfold descriptor
  unfold decode at ok
  split at ok
  · simp at ok; split <;> omega
  split at ok
  · contradiction
  next nz =>
    have lt := (marker hx nz).1
    simp at ok
    split <;> omega

theorem partialByte (hx : x < 256) (ok : decode d x = some bits) (odd : d%2 = 1) :
    1 ≤ bits%8 ∧ bits%8 ≤ 7 ∧ x % (2^(8-bits%8)) = 2^(7-bits%8) := by
  have nz : x%128 ≠ 0 := by
    intro h
    rw [refused.mpr ⟨odd,h⟩] at ok
    contradiction
  obtain ⟨lt,_,eq⟩ := marker hx nz
  simp [decode,odd,nz] at ok
  rw [show 8-bits%8 = zeros 8 x + 1 by omega,show 7-bits%8 = zeros 8 x by omega]
  exact ⟨by omega,by omega,eq⟩

def d2 (c : Record) := 2*c.payload.length - c.odd.toNat

theorem field (v : c.valid) : d2 c < 256 ∧ count (d2 c) = c.payload.length ∧
    d2 c%2 = c.odd.toNat := by
  obtain ⟨_,nonempty,size,_⟩ := v
  rw [(halves _).2.2]
  unfold d2
  cases h : c.odd <;> simp [h] at * <;> omega

theorem complete (v : c.valid) :
    Graph.complete c = true ↔ (decode (d2 c) (finalByte c.payload)).isSome = true := by
  have flag := (field v).2.2
  rw [←Option.ne_none_iff_isSome,ne_eq,refused,flag]
  cases h : c.odd <;> simp [Graph.complete,h,finalByte]

theorem record (v : c.valid) (good : Graph.complete c = true) :
    ∃ b, rust (d2 c) c.payload = some b ∧ cpp (d2 c) (finalByte c.payload) = some b ∧
      b < 1024 ∧ descriptor b = d2 c ∧ (b+7)/8 = c.payload.length := by
  obtain ⟨bound,len,_⟩ := field v
  have data : Inverse.Bytes c.payload := v.2.2.2
  have hx := byteBound data
  obtain ⟨b,ok⟩ := Option.isSome_iff_exists.mp ((complete v).mp good)
  rw [readers data len.symm,cppEq hx,ok]
  exact ⟨b,rfl,rfl,by rw [←len]; exact range bound hx ok⟩

theorem refusedRecord (v : c.valid) (bad : Graph.complete c = false) :
    rust (d2 c) c.payload = none ∧ cpp (d2 c) (finalByte c.payload) = none := by
  have data : Inverse.Bytes c.payload := v.2.2.2
  rw [readers data (field v).2.1.symm,cppEq (byteBound data),and_self]
  have h := complete v
  simp [bad] at h
  exact h

theorem reconstructed {raw rs : List Nat} {cs : List Record} (bytes : Inverse.Bytes raw)
    (accepted : Graph.read n raw = some (rs,cs)) :
    ∃ w z, Wide.fits w z rs cs ∧ raw = Wide.pack w z rs cs ∧
      Graph.structural [] cs = true := by
  unfold Graph.read at accepted
  obtain ⟨w,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨z,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · contradiction
  obtain ⟨⟨roots,cells⟩,h,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at accepted
  split at accepted
  next judge =>
    simp at accepted
    obtain ⟨rfl,rfl⟩ := accepted
    have widths : Inverse.Widths w z := by unfold Inverse.Widths; omega
    obtain ⟨fit,e⟩ := (Inverse.frameIff bytes widths).mp h
    rw [Inverse.plainFrame] at e
    refine ⟨w,z,fit,e.symm,?_⟩
    cases s : Graph.structural [] cells
    · simp [Graph.judge,Graph.validGraph,s] at judge
    · rfl
  · contradiction

theorem graph {raw rs : List Nat} {cs : List Record} (bytes : Inverse.Bytes raw)
    (accepted : Graph.read n raw = some (rs,cs)) (hc : c ∈ cs) :
    ∃ b, rust (d2 c) c.payload = some b ∧ cpp (d2 c) (finalByte c.payload) = some b ∧
      b < 1024 ∧ descriptor b = d2 c ∧ (b+7)/8 = c.payload.length := by
  obtain ⟨w,z,fit,_,s⟩ := reconstructed bytes accepted
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := fit
  apply record (all c hc).1
  simp only [Graph.structural,Bool.and_eq_true,List.all_eq_true] at s
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  exact (s.2 _ (Depth.listed (c := cs[i]) (i := i) (by simp))).2

theorem boundedDescriptor (ok : bits < 1024) :
    descriptor bits < 256 ∧ count (descriptor bits) = (bits+7)/8 := by
  rw [(halves _).2.2]
  unfold descriptor
  split <;> omega

theorem aligned (div : bits%8 = 0) (x : Nat) : decode (descriptor bits) x = some bits := by
  simp [descriptor,div,decode]
  omega

theorem tagged (hx : x < 256) (nz : x%128 ≠ 0)
    (tag : zeros 8 x = 7-bits%8) : decode (descriptor bits) x = some bits := by
  have lt := (marker hx nz).1
  have odd : bits%8 ≠ 0 := by omega
  simp [descriptor,decode,odd,nz]
  omega

end Cells.Payload

#print axioms Cells.Payload.halves
#print axioms Cells.Payload.mask
#print axioms Cells.Payload.marker
#print axioms Cells.Payload.cppEq
#print axioms Cells.Payload.last
#print axioms Cells.Payload.rustEq
#print axioms Cells.Payload.byteBound
#print axioms Cells.Payload.readers
#print axioms Cells.Payload.refused
#print axioms Cells.Payload.range
#print axioms Cells.Payload.partialByte
#print axioms Cells.Payload.field
#print axioms Cells.Payload.complete
#print axioms Cells.Payload.record
#print axioms Cells.Payload.refusedRecord
#print axioms Cells.Payload.reconstructed
#print axioms Cells.Payload.graph
#print axioms Cells.Payload.boundedDescriptor
#print axioms Cells.Payload.aligned
#print axioms Cells.Payload.tagged

namespace Cells.Frames

variable {cs ds : List Record} {rs ss : List Nat} {t : Reindex.Table}
  {w z i j b : Nat} {c : Record} {idx crc : Bool}

-- Use one distinct preimage per destination. A source index cannot
-- account for two different destinations because slot is a function.
theorem erase (f : Nat → Nat) (xs : List Nat) (mem : i ∈ xs) :
    (xs.map f).sum = f i + ((xs.erase i).map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = i
    · simp [eq]
    rw [List.erase_cons_tail (by simpa using eq)]
    have := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem cover (f g slot : Nat → Nat) (xs ys : List Nat) (unique : ys.Nodup)
    (h : ∀ j ∈ ys, ∃ i ∈ xs, slot i = j ∧ f i = g j) :
    (ys.map g).sum ≤ (xs.map f).sum ∧
      (ys.length = xs.length → (ys.map g).sum = (xs.map f).sum) := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp
  | cons y ys ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨i,mem,image,eq⟩ := h y (by simp)
    have sub : ∀ j ∈ ys, ∃ k ∈ xs.erase i, slot k = j ∧ f k = g j := by
      intro j hj
      obtain ⟨k,hk,e,cost⟩ := h j (by simp [hj])
      have ne : k ≠ i := by
        rintro rfl
        rw [← e,image] at hj
        contradiction
      exact ⟨k,(List.mem_erase_of_ne ne).mpr hk,e,cost⟩
    obtain ⟨le,same⟩ := ih _ rest sub
    have len := List.length_erase_of_mem mem
    rw [List.map_cons,List.sum_cons,erase f xs mem,List.length_cons]
    exact ⟨by omega,fun hlen => by rw [same (by omega),eq]⟩

def extra (w : Nat) (c : Record) := c.payload.length + c.refs.length*w
def cost (w : Nat) (cs : List Record) (i : Nat) :=
  ((cs[i]?).map (extra w)).getD 0
def body (w : Nat) (cs : List Record) := (cs.flatMap (Wide.wire w)).length

theorem byIndex (w : Nat) (cs : List Record) :
    (List.range cs.length).map (cost w cs) = cs.map (extra w) := by
  apply List.ext_getElem
  · simp
  intro i hi _
  have bound : i < cs.length := by simpa using hi
  simp [cost,bound]

theorem mapped (h : Reindex.Valid cs ds rs ss t) (w : Nat) (hj : j < ds.length) :
    ∃ i, i < cs.length ∧ Reindex.slot t i = j ∧ cost w cs i = cost w ds j := by
  obtain ⟨i,reach,rfl⟩ := Reindex.preimage h hj
  have live := Reindex.retained h reach
  obtain ⟨c,a,d,_⟩ := Reindex.assigned h live
  exact ⟨i,live.1,rfl,by simp [cost,a,d,extra,Reindex.move]⟩

theorem nonincreasing (h : Reindex.Valid cs ds rs ss t) (w : Nat) :
    (ds.map (extra w)).sum ≤ (cs.map (extra w)).sum ∧
    (ds.length = cs.length → (ds.map (extra w)).sum = (cs.map (extra w)).sum) := by
  have r := cover (cost w cs) (cost w ds) (Reindex.slot t)
    (List.range cs.length) (List.range ds.length) List.nodup_range (by
      simpa only [List.mem_range] using fun j hj => mapped h w (j := j) hj)
  simpa only [byIndex,List.length_range] using r

theorem manyLength (w : Nat) (xs : List Nat) : (Wide.many w xs).length = xs.length*w := by
  induction xs with
  | nil => simp [Wide.many]
  | cons a xs ih =>
    simp only [Wide.many,List.flatMap_cons,List.length_append,Frame.emitLength] at *
    rw [ih,List.length_cons,Nat.add_mul]
    omega

theorem bodyLength (w : Nat) (cs : List Record) :
    body w cs = cs.length*2 + (cs.map (extra w)).sum := by
  induction cs with
  | nil => simp [body]
  | cons c cs ih =>
    simp only [body,List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,
      List.sum_cons] at *
    rw [ih,Wide.wire]
    simp only [List.length_cons,List.length_append,manyLength,extra]
    omega

theorem saved (h : Reindex.Valid cs ds rs ss t) (w : Nat) :
    body w ds + (cs.length-ds.length)*2 ≤ body w cs := by
  have := (nonincreasing h w).1
  have := Reindex.bounded h
  rw [bodyLength,bodyLength]
  omega

theorem bodyLe (h : Reindex.Valid cs ds rs ss t) (w : Nat) :
    body w ds ≤ body w cs := by
  have := saved h w
  omega

theorem bodyEq (h : Reindex.Valid cs ds rs ss t) (same : ds.length = cs.length) (w : Nat) :
    body w ds = body w cs := by
  rw [bodyLength,bodyLength,same,(nonincreasing h w).2 same]

theorem targetRow (h : Reindex.Valid cs ds rs ss t) (hc : c ∈ ds) :
    ∃ a ∈ cs, c = Reindex.move t a := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨i,r,e⟩ := Reindex.preimage h hj
  obtain ⟨a,ha,d,_⟩ := Reindex.assigned h (Reindex.retained h r)
  rw [e,List.getElem?_eq_getElem hj] at d
  exact ⟨a,List.mem_of_getElem? ha,Option.some.inj d⟩

theorem targetFit (h : Reindex.Valid cs ds rs ss t) (fit : Wide.fits w z rs cs) :
    Wide.fits w z ss ds := by
  obtain ⟨a,b,c,d,n,r,size,_,rows⟩ := fit
  have cells := Nat.lt_of_le_of_lt (Reindex.bounded h) n
  have roots := (Graph.rootedIff.mp (Graph.targetRoots h)).2
  refine ⟨a,b,c,d,cells,by rw [Reindex.count h]; exact r,
    Nat.lt_of_le_of_lt (bodyLe h w) size,fun i hi => Nat.lt_trans (roots i hi) cells,?_⟩
  intro x hx
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp,rfl⟩ := targetRow h hx
    simpa [Reindex.move,Record.valid] using (rows p hp).1
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  intro j hj
  exact Nat.lt_trans (h.dst _ (Depth.listed (i := i) (c := ds[i]) (by simp)) j hj).2 cells

-- The largest encoded cache entry has the final body offset as its
-- quotient by two. Even capacity leaves room for either occurrence bit.
theorem entryBound (w : Nat) (refs : List Nat) (i base : Nat) (cs : List Record)
    {x : Nat} (mem : x ∈ Cache.entries w refs i base cs) :
    x ≤ 2*(base + body w cs)+1 := by
  induction cs generalizing i base with
  | nil => simp [Cache.entries] at mem
  | cons c cs ih =>
    rw [Cache.entries,List.mem_cons] at mem
    have eq : body w (c::cs) = (Wide.wire w c).length + body w cs := by
      simp only [body,List.flatMap_cons,List.length_append]
    rw [eq]
    rcases mem with rfl|next
    · unfold Cache.entry
      split <;> omega
    have := ih _ _ next
    omega

theorem finalEntry (w : Nat) (refs : List Nat) (i base : Nat) (cs : List Record)
    (ne : cs ≠ []) :
    ∃ x ∈ Cache.entries w refs i base cs, 2*(base + body w cs) ≤ x := by
  induction cs generalizing i base with
  | nil => contradiction
  | cons c cs ih =>
    have eq : body w (c::cs) = (Wide.wire w c).length + body w cs := by
      simp only [body,List.flatMap_cons,List.length_append]
    rw [eq,Cache.entries]
    by_cases empty : cs = []
    · subst cs
      refine ⟨_,List.mem_cons_self,?_⟩
      have : body w [] = 0 := rfl
      unfold Cache.entry
      omega
    obtain ⟨x,hx,le⟩ := ih (i+1) (base + (Wide.wire w c).length) empty
    exact ⟨x,List.mem_cons_of_mem _ hx,by omega⟩

theorem cacheIff (w : Nat) (rs : List Nat) (cs : List Record) (hz : 0 < z) :
    (∀ x ∈ Cache.table w rs cs, x < 256^z) ↔ 2*body w cs < 256^z := by
  constructor
  · intro all
    by_cases empty : cs = []
    · subst cs
      simp [body,Nat.pow_pos]
    obtain ⟨x,hx,le⟩ := finalEntry w (rs ++ cs.flatMap Record.refs) 0 0 cs empty
    have := all x hx
    omega
  intro bound x hx
  have le := entryBound w (rs ++ cs.flatMap Record.refs) 0 0 cs hx
  cases z with
  | zero => contradiction
  | succ k => rw [Nat.pow_succ] at *; omega

inductive Kind where
  | basic (index : Bool)
  | cache

def slotBytes (k : Kind) (z : Nat) := match k with
  | .basic false => 0
  | _ => z

def write (k : Kind) (crc : Bool) := match k with
  | .basic index => Frame.frame index crc
  | .cache => Cache.frame crc

def read (k : Kind) (crc : Bool) := match k with
  | .basic index => Frame.parse index crc
  | .cache => Cache.parse crc

def fits (k : Kind) (w z : Nat) (rs : List Nat) (cs : List Record) :=
  Wide.fits w z rs cs ∧ (k = .cache → 2*body w cs < 256^z)

variable {k : Kind} {src dst target : List Nat}

theorem readIff (bytes : Inverse.Bytes src) (widths : Inverse.Widths w z) :
    read k crc w z src = some (rs,cs) ↔ fits k w z rs cs ∧ write k crc w z rs cs = src := by
  cases k with
  | basic idx => simp [read,write,fits,Inverse.frameIff bytes widths]
  | cache =>
    simp only [read,write,fits,Inverse.cacheIff bytes widths,cacheIff _ _ _ widths.2.2.1]
    simp [and_assoc,and_comm]

theorem transfers (h : Reindex.Valid cs ds rs ss t) (f : fits k w z rs cs) :
    fits k w z ss ds := by
  refine ⟨targetFit h f.1,fun cache => ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (bodyLe h w)) (f.2 cache)

theorem output (f : fits k w z rs cs) (crc : Bool) :
    Inverse.Bytes (write k crc w z rs cs) := by
  cases k with
  | basic idx => exact Frame.byteRange idx crc w z rs cs f.1
  | cache => exact Cache.byteRange crc w z rs cs f.1

theorem reads (f : fits k w z rs cs) (crc : Bool) :
    read k crc w z (write k crc w z rs cs) = some (rs,cs) := by
  obtain ⟨a,b,c,d,_⟩ := f.1
  exact (readIff (output f crc) ⟨a,b,c,d⟩).mpr ⟨f,rfl⟩

theorem checksumLength (xs : List Nat) : (Frame.checksum xs).length = 4 := by
  simp [Frame.checksum,Frame.emitLength]

theorem length (k : Kind) (crc : Bool) (w z : Nat) (rs : List Nat) (cs : List Record) :
    (write k crc w z rs cs).length =
      6 + 3*w + z + rs.length*w + cs.length * slotBytes k z + body w cs + crc.toNat*4 := by
  cases k with
  | basic idx =>
    cases crc <;> cases idx <;>
      simp [write,Frame.frame,slotBytes,Frame.emitLength,manyLength,Frame.indexLength,
        checksumLength,body] <;> omega
  | cache =>
    cases crc <;>
      simp [write,Cache.frame,slotBytes,Frame.emitLength,manyLength,Cache.table,Cache.entriesLength,
        checksumLength,body] <;> omega

theorem frameBound (h : Reindex.Valid cs ds rs ss t) (k : Kind) (crc : Bool) (w z : Nat) :
    (write k crc w z ss ds).length + (cs.length - ds.length)*(2 + slotBytes k z) ≤
      (write k crc w z rs cs).length := by
  have same := Nat.sub_add_cancel (Reindex.bounded h)
  have diff := congrArg (· * slotBytes k z) same
  simp only [Nat.add_mul] at diff
  have bound := saved h w
  rw [length,length,Reindex.count h,Nat.mul_add]
  omega

theorem equalLength (h : Reindex.Valid cs ds rs ss t) (k : Kind) (crc : Bool) (w z : Nat) :
    (write k crc w z ss ds).length = (write k crc w z rs cs).length ↔
      ds.length = cs.length := by
  constructor
  · intro eq
    have bound := frameBound h k crc w z
    have := Reindex.bounded h
    rw [Nat.mul_add] at bound
    omega
  intro same
  rw [length,length,Reindex.count h,same,bodyEq h same]

-- A plain proposal supplies the new order. Keep the input envelope
-- settings and recompute the body, index, use bits and checksum.
def convert (k : Kind) (crc : Bool) (w z : Nat) (src target : List Nat) := do
  let (rs,cs) ← read k crc w z src
  let (ss,ds) ← Wide.unpack target
  if Reindex.verify cs ds rs ss (Reindex.infer cs ds rs ss) then
    some (write k crc w z ss ds)
  else none

theorem translated (ok : convert k crc w z src target = some dst) :
    ∃ rs cs ss ds t, read k crc w z src = some (rs,cs) ∧
      Wide.unpack target = some (ss,ds) ∧ Reindex.Valid cs ds rs ss t ∧
      write k crc w z ss ds = dst := by
  unfold convert at ok
  obtain ⟨⟨roots,cells⟩,a,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨roots',cells'⟩,b,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp at ok
  exact ⟨_,_,_,_,_,a,b,Reindex.validIff.mp ok.1,ok.2⟩

theorem certified (bytes : Inverse.Bytes src) (widths : Inverse.Widths w z)
    (ok : convert k crc w z src target = some dst) :
    ∃ rs cs ss ds t, read k crc w z src = some (rs,cs) ∧
      Wide.unpack target = some (ss,ds) ∧ Reindex.Valid cs ds rs ss t ∧
      Inverse.Bytes dst ∧ read k crc w z dst = some (ss,ds) ∧
      dst.length + (cs.length-ds.length)*(2+slotBytes k z) ≤ src.length ∧
      (dst.length = src.length ↔ ds.length = cs.length) := by
  obtain ⟨rs,cs,ss,ds,t,a,b,h,rfl⟩ := translated ok
  obtain ⟨f,eq⟩ := (readIff bytes widths).mp a
  have good := transfers h f
  exact ⟨_,_,_,_,_,a,b,h,output good crc,reads good crc,
    by rw [←eq]; exact frameBound h _ _ _ _,
    by rw [←eq]; exact equalLength h _ _ _ _⟩

theorem noGrowth (bytes : Inverse.Bytes src) (widths : Inverse.Widths w z)
    (ok : convert k crc w z src target = some dst) : dst.length ≤ src.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,le,_⟩ := certified bytes widths ok
  exact Nat.le_trans (Nat.le_add_right _ _) le

def approved (k : Kind) (crc : Bool) (w z b : Nat) (hash : Roots.Hash) (raw : List Nat) := do
  let (rs,cs) ← read k crc w z raw
  if Graph.judge rs cs b = some true then some (rs.map (Depth.value cs hash)) else none

theorem ordered (bytes : Inverse.Bytes src) (widths : Inverse.Widths w z)
    (ok : convert k crc w z src target = some dst) (hash : Roots.Hash)
    {values : List (Nat × List Nat)} (yes : approved k crc w z b hash src = some values) :
    approved k crc w z b hash dst = some values := by
  obtain ⟨rs,cs,ss,ds,t,a,_,h,_,d,_⟩ := certified bytes widths ok
  simp [approved,a] at yes
  simp [approved,d,Graph.preserves h yes.1,←Reindex.ordered h hash,yes.2]

theorem reuse (f : fits k w z rs cs) (a : Wide.unpack target = some (ss,ds))
    (ok : Reindex.verify cs ds rs ss (Reindex.infer cs ds rs ss) = true) (crc : Bool) :
    convert k crc w z (write k crc w z rs cs) target = some (write k crc w z ss ds) := by
  simp [convert,reads f crc,a,ok]


theorem bodyMono (cs : List Record) (le : i ≤ w) : body i cs ≤ body w cs := by
  rw [bodyLength,bodyLength]
  apply Nat.add_le_add_left
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,extra]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) ih

theorem lengthMono (rs : List Nat) (cs : List Record) (k : Kind) (crc : Bool)
    (wi : i ≤ w) (zj : j ≤ z) :
    (write k crc i j rs cs).length ≤ (write k crc w z rs cs).length := by
  rw [length,length]
  have slots : slotBytes k j ≤ slotBytes k z := by
    cases k with
    | basic idx => cases idx <;> simp [slotBytes,zj]
    | cache => exact zj
  have a := Nat.mul_le_mul_left rs.length wi
  have b := Nat.mul_le_mul_left cs.length slots
  have d := bodyMono cs wi
  omega

theorem narrowed (h : Reindex.Valid cs ds rs ss t) (fit : fits k w z rs cs)
    (wi : 0 < i ∧ i ≤ w) (zj : 0 < j ∧ j ≤ z)
    (cells : ds.length < 256^i) (roots : ss.length < 256^i)
    (size : body i ds < 256^j) (cache : k = .cache → 2*body i ds < 256^j) :
    fits k i j ss ds := by
  obtain ⟨_,b,_,d,_,_,_,_,rows⟩ := targetFit h fit.1
  have bounded := (Graph.rootedIff.mp (Graph.targetRoots h)).2
  refine ⟨⟨wi.1,by omega,zj.1,by omega,cells,roots,size,
    fun x hx => Nat.lt_trans (bounded x hx) cells,?_⟩,cache⟩
  intro x hx
  refine ⟨(rows x hx).1,?_⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp hx
  intro r hr
  exact Nat.lt_trans (h.dst _ (Depth.listed (i := l) (c := ds[l]) (by simp)) r hr).2 cells

end Cells.Frames

#print axioms Cells.Frames.erase
#print axioms Cells.Frames.cover
#print axioms Cells.Frames.byIndex
#print axioms Cells.Frames.mapped
#print axioms Cells.Frames.nonincreasing
#print axioms Cells.Frames.manyLength
#print axioms Cells.Frames.bodyLength
#print axioms Cells.Frames.saved
#print axioms Cells.Frames.bodyLe
#print axioms Cells.Frames.bodyEq
#print axioms Cells.Frames.targetRow
#print axioms Cells.Frames.targetFit
#print axioms Cells.Frames.entryBound
#print axioms Cells.Frames.finalEntry
#print axioms Cells.Frames.cacheIff
#print axioms Cells.Frames.readIff
#print axioms Cells.Frames.transfers
#print axioms Cells.Frames.output
#print axioms Cells.Frames.reads
#print axioms Cells.Frames.checksumLength
#print axioms Cells.Frames.length
#print axioms Cells.Frames.frameBound
#print axioms Cells.Frames.equalLength
#print axioms Cells.Frames.translated
#print axioms Cells.Frames.certified
#print axioms Cells.Frames.noGrowth
#print axioms Cells.Frames.ordered
#print axioms Cells.Frames.reuse
#print axioms Cells.Frames.bodyMono
#print axioms Cells.Frames.lengthMono
#print axioms Cells.Frames.narrowed


namespace Cells.Width

-- Shifting away one low byte per iteration mirrors the Rust byte counter.
def digits (n : Nat) : Nat :=
  if h : n = 0 then 0 else digits (n >>> 8) + 1
termination_by n
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (by omega) (by decide)

variable {n r w z i j : Nat}

theorem capacity (n w : Nat) : digits n ≤ w ↔ n < 256^w := by
  induction w generalizing n with
  | zero =>
    rw [digits]
    split <;> simp_all
  | succ w ih =>
    rw [digits,Nat.pow_succ]
    split
    · subst n
      exact iff_of_true (by omega) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    rw [Nat.succ_le_succ_iff,ih,Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_iff_lt_mul (by decide)

theorem fit (n : Nat) : n < 256^(digits n) := (capacity n _).mp (Nat.le_refl _)

theorem monotone (le : i ≤ n) : digits i ≤ digits n :=
  (capacity i _).mpr (Nat.lt_of_le_of_lt le (fit _))

theorem positive (hn : 0 < n) : 0 < digits n := by
  rw [digits]
  split <;> omega

-- The bounded ascending scan returns none if no tested width fits.
def scan (n i : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => if n ≥ 1 <<< (8*i) then scan n (i+1) fuel else some i

theorem threshold (i : Nat) : 1 <<< (8*i) = 256^i := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]

theorem scanEq (n i fuel : Nat) (start : i ≤ digits n) (limit : digits n < i + fuel) :
    scan n i fuel = some (digits n) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [scan,threshold]
    split
    · have : ¬digits n ≤ i := by rw [capacity]; omega
      exact ih (i+1) (by omega) (by omega)
    have : digits n ≤ i := (capacity _ _).mpr (by omega)
    rw [Nat.le_antisymm start this]

theorem scanStart (bound : n < 256^w) : scan n 0 (w+1) = some (digits n) := by
  apply scanEq n 0 _ (Nat.zero_le _)
  have := (capacity n w).mpr bound
  omega

theorem agreement (n r : Nat) : digits (max n r) = digits n ↔ r < 256^(digits n) := by
  have low : digits n ≤ digits (max n r) := monotone (Nat.le_max_left _ _)
  rw [Nat.le_antisymm_iff,Nat.max_def]
  split
  · rename_i h
    rw [capacity]
    exact and_iff_left (monotone h)
  · exact iff_of_true ⟨Nat.le_refl _,Nat.le_refl _⟩ (Nat.lt_of_le_of_lt (by omega) (fit n))

theorem repeated : digits 1 = 1 ∧ digits (max 1 256) = 2 := by
  have h := (capacity 1 1).mpr (by decide)
  have t := positive (n := 1) (by decide)
  have x := (capacity (max 1 256) 2).mpr (by decide)
  have y : ¬digits (max 1 256) ≤ 1 := by rw [capacity]; decide
  omega

open Frames

def offset (k : Kind) (b : Nat) := match k with
  | .cache => 2*b
  | .basic _ => b

def raw (cs : List Record) := (cs.map (fun c => 2 + c.payload.length)).sum
def refs (cs : List Record) := (cs.map (fun c => c.refs.length)).sum

theorem counted (cs : List Record) (w : Nat) : body w cs = raw cs + refs cs*w := by
  rw [bodyLength]
  unfold raw refs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,extra]
    omega

theorem offsetFit (k : Kind) (n z : Nat) : offset k n < 256^z ↔
    n < 256^z ∧ (k = .cache → 2*n < 256^z) := by
  cases k <;> simp [offset] <;> omega

theorem offsetMono (k : Kind) (le : i ≤ n) : offset k i ≤ offset k n := by
  cases k <;> simp [offset] <;> omega

def selected (k : Kind) (rs : List Nat) (cs : List Record) :=
  let w := digits (max cs.length rs.length)
  (w, digits (offset k (body w cs)))

def native (k : Kind) (cells bytes links : Nat) := do
  let w ← scan cells 0 5
  let z ← scan (offset k (bytes + links*w)) 0 8
  return (w,z)

variable {k : Kind} {rs ss : List Nat} {cs ds : List Record} {t : Reindex.Table}

-- The C++ scan is compared only where no shift by the word size is needed.
theorem formula (cells : cs.length < 256^4)
    (size : offset k (body (digits cs.length) cs) < 256^7) :
    native k cs.length (raw cs) (refs cs) =
      some (digits cs.length, digits (offset k (body (digits cs.length) cs))) := by
  unfold native
  rw [scanStart cells]
  simp only [bind,Option.bind]
  rw [←counted,scanStart size]
  rfl

theorem sameIff (cells : cs.length < 256^4)
    (size : offset k (body (digits cs.length) cs) < 256^7) :
    native k cs.length (raw cs) (refs cs) = some (selected k rs cs) ↔
      rs.length < 256^(digits cs.length) := by
  rw [formula cells size,←agreement]
  simp only [selected,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun h => h.1.symm,fun h => by rw [h];simp⟩

theorem patched (cells : max cs.length rs.length < 256^4)
    (size : offset k (body (digits (max cs.length rs.length)) cs) < 256^7) :
    native k (max cs.length rs.length) (raw cs) (refs cs) = some (selected k rs cs) := by
  unfold native
  rw [scanStart cells]
  simp only [bind,Option.bind]
  rw [←counted,scanStart size]
  rfl

theorem minimum (f : fits k w z rs cs) :
    (selected k rs cs).1 ≤ w ∧ (selected k rs cs).2 ≤ z := by
  obtain ⟨⟨_,_,_,_,cnt,roots,size,_⟩,cache⟩ := f
  have wi := (capacity (max cs.length rs.length) w).mpr (by omega)
  exact ⟨wi,(capacity _ _).mpr (Nat.lt_of_le_of_lt (offsetMono k (bodyMono cs wi))
    ((offsetFit k _ _).mpr ⟨size,cache⟩))⟩

theorem usable (h : Reindex.Valid cs ds rs ss t) (f : fits k w z rs cs)
    (alive : 0 < ds.length) :
    fits k (selected k ss ds).1 (selected k ss ds).2 ss ds := by
  obtain ⟨wi,zj⟩ := minimum (transfers h f)
  have p := Nat.lt_of_lt_of_le alive (Nat.le_max_left ds.length ss.length)
  have q := Wide.minSize (selected k ss ds).1 ds
  have pos : 0 < body (selected k ss ds).1 ds := Nat.lt_of_lt_of_le (by omega) q
  have cap := (offsetFit k (body (selected k ss ds).1 ds) _).mp (fit _)
  have bound := Nat.max_lt.mp (fit (max ds.length ss.length))
  have scale : 0 < offset k (body (selected k ss ds).1 ds) := by
    cases k <;> simp only [offset] at * <;> omega
  exact narrowed h f ⟨positive p,wi⟩ ⟨positive scale,zj⟩ bound.1 bound.2 cap.1 cap.2

def encode (k : Kind) (crc : Bool) (ss : List Nat) (ds : List Record) :=
  let widths := selected k ss ds
  write k crc widths.1 widths.2 ss ds

theorem shortest (f : fits k i j ss ds) (crc : Bool) :
    (encode k crc ss ds).length ≤ (write k crc i j ss ds).length :=
  lengthMono _ _ _ _ (minimum f).1 (minimum f).2

theorem unique (f : fits k i j ss ds) (crc : Bool)
    (eq : (encode k crc ss ds).length = (write k crc i j ss ds).length) :
    selected k ss ds = (i,j) := by
  obtain ⟨a,b⟩ := minimum f
  have mono := bodyMono ds a
  have slots : slotBytes k (selected k ss ds).2 ≤ slotBytes k j := by
    cases k with
    | basic idx => cases idx <;> simp [slotBytes,b]
    | cache => exact b
  have mul := Nat.mul_le_mul_left ss.length a
  have idx := Nat.mul_le_mul_left ds.length slots
  simp only [encode,Frames.length] at eq
  exact Prod.ext (by simp only;omega) (by simp only;omega)

variable {src target dst : List Nat} {crc : Bool}

theorem canonical (bytes : Inverse.Bytes src) (widths : Inverse.Widths w z)
    (ok : convert k crc w z src target = some dst) (a : Wide.unpack target = some (ss,ds))
    (alive : 0 < ds.length) :
    let choice := selected k ss ds
    let out := encode k crc ss ds
    Inverse.Bytes out ∧ Frames.read k crc choice.1 choice.2 out = some (ss,ds) ∧
      out.length ≤ dst.length ∧ dst.length ≤ src.length := by
  obtain ⟨rs,cs,ss',ds',t,b,c,h,eq⟩ := translated ok
  rw [a] at c
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj c)
  have f := ((readIff bytes widths).mp b).1
  have g := usable h f alive
  exact ⟨output g _,reads g _,by rw [←eq]; exact shortest (transfers h f) _,
    noGrowth bytes widths ok⟩

theorem preserved (h : Reindex.Valid cs ds rs ss t) (f : fits k w z rs cs)
    (alive : 0 < ds.length) (hash : Roots.Hash) (b : Nat)
    (yes : Graph.judge rs cs b = some true) (crc : Bool) :
    approved k crc (selected k ss ds).1 (selected k ss ds).2 b hash (encode k crc ss ds) =
      some (rs.map (Depth.value cs hash)) := by
  have g := usable h f alive
  simp [approved,encode,reads g crc,Graph.preserves h yes,Reindex.ordered h hash]

end Cells.Width

#print axioms Cells.Width.capacity
#print axioms Cells.Width.fit
#print axioms Cells.Width.monotone
#print axioms Cells.Width.positive
#print axioms Cells.Width.threshold
#print axioms Cells.Width.scanEq
#print axioms Cells.Width.scanStart
#print axioms Cells.Width.agreement
#print axioms Cells.Width.repeated
#print axioms Cells.Width.counted
#print axioms Cells.Width.offsetFit
#print axioms Cells.Width.offsetMono
#print axioms Cells.Width.formula
#print axioms Cells.Width.sameIff
#print axioms Cells.Width.patched
#print axioms Cells.Width.minimum
#print axioms Cells.Width.usable
#print axioms Cells.Width.shortest
#print axioms Cells.Width.unique
#print axioms Cells.Width.canonical
#print axioms Cells.Width.preserved


namespace Cells.Visit
open Reindex

structure State where
  pre : List Nat
  done : List Nat
  order : List Nat

def empty : State := ⟨[],[],[]⟩
def cell (cs : List Record) (i : Nat) := cs[i]?.getD ⟨false,false,[],[]⟩
def edges (cs : List Record) (i : Nat) := (cell cs i).refs

def allocate (s : State) (i : Nat) : State :=
  if i ∈ s.order then s else {s with order := i :: s.order}

-- Output order is the reverse of allocation order. A zero-weight child
-- is visited during the preliminary pass, before ordinary children.
def walk (cs : List Record) (zero : Nat → Bool) : Nat → Bool → State → Nat → State
  | 0, _, s, _ => s
  | fuel+1, pre, s, i =>
    if i ∈ s.done then s else
    let rev := (edges cs i).reverse
    let next := if (pre || zero i) && !(s.pre.contains i) then
      let t := rev.foldl (fun a j => walk cs zero fuel (zero j == false) a j) s
      {t with pre := i :: t.pre}
    else s
    if pre then next else
    let t := rev.foldl (walk cs zero fuel false) next
    let u := rev.foldl allocate t
    {u with done := i :: u.done}

def run (cs : List Record) (rs : List Nat) (zero : Nat → Bool) :=
  let w := walk cs zero cs.length
  let s := rs.foldl (fun a i => w false (w true a i) i) empty
  rs.foldl allocate s

def Grows (s t : State) := (∀ i ∈ s.done, i ∈ t.done) ∧ (∀ i ∈ s.order, i ∈ t.order)

structure Good (cs : List Record) (rs : List Nat) (s : State) : Prop where
  live : ∀ i ∈ s.done, Reach cs rs i
  children : ∀ i ∈ s.done, ∀ j ∈ edges cs i, j ∈ s.order
  finished : ∀ i ∈ s.order, i ∈ s.done
  once : s.order.Nodup
  later : ∀ i ∈ s.order, ∀ j ∈ edges cs i, s.order.idxOf i < s.order.idxOf j

variable {cs : List Record} {rs xs : List Nat} {s t u : State} {i j : Nat}

theorem stay (s : State) : Grows s s := ⟨fun _ h => h,fun _ h => h⟩
theorem chain (a : Grows s t) (b : Grows t u) : Grows s u :=
  ⟨fun i h => b.1 _ (a.1 i h),fun i h => b.2 _ (a.2 i h)⟩

theorem listed (hi : i < cs.length) : cs[i]? = some (cell cs i) := by
  simp [cell,hi]

theorem forward (v : Depth.Valid cs) (hi : i < cs.length) (hj : j ∈ edges cs i) :
    i < j ∧ j < cs.length := v _ (Depth.listed (listed hi)) j hj

theorem link (v : Depth.Valid cs) (g : Good cs rs s) (hi : i < cs.length)
    (done : i ∈ s.done) :
    Good cs rs (allocate s i) ∧ Grows s (allocate s i) ∧ i ∈ (allocate s i).order := by
  unfold allocate
  split
  · exact ⟨g,stay _,by assumption⟩
  rename_i fresh
  refine ⟨⟨g.live,fun a ha b hb => List.mem_cons_of_mem _ (g.children a ha b hb),
    ?_,List.nodup_cons.mpr ⟨fresh,g.once⟩,?_⟩,
    ⟨fun _ h => h,fun _ h => List.mem_cons_of_mem _ h⟩,by simp⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · exact done
    exact g.finished _ old
  intro a ha b hb
  rcases List.mem_cons.mp ha with rfl|old
  · have ne := Nat.ne_of_lt (forward v hi hb).1
    simp [List.idxOf_cons,ne]
  have x : a ≠ i := by rintro rfl; exact fresh old
  have y : b ≠ i := by rintro rfl; exact fresh (g.children _ (g.finished _ old) _ hb)
  simpa [List.idxOf_cons,x,y,Ne.symm x,Ne.symm y] using g.later _ old _ hb

theorem batch (f : State → Nat → State) (g : Good cs rs s)
    (next : ∀ i ∈ xs, ∀ t, Good cs rs t → Grows s t →
      Good cs rs (f t i) ∧ Grows t (f t i)) :
    Good cs rs (xs.foldl f s) ∧ Grows s (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact ⟨g,stay _⟩
  | cons i xs ih =>
    obtain ⟨a,b⟩ := next i (by simp) s g (stay _)
    obtain ⟨c,d⟩ := ih a (fun j hj t gt l => next j (by simp [hj]) t gt (chain b l))
    exact ⟨c,chain b d⟩

theorem each (f : State → Nat → State) (g : Good cs rs s)
    (next : ∀ i ∈ xs, ∀ t, Good cs rs t → Grows s t →
      Good cs rs (f t i) ∧ Grows t (f t i))
    (holds : State → Nat → Prop)
    (persist : ∀ {a b : State}, Grows a b → ∀ i, holds a i → holds b i)
    (now : ∀ i ∈ xs, ∀ t, Good cs rs t → Grows s t → holds (f t i) i) :
    ∀ i ∈ xs, holds (xs.foldl f s) i := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨a,b⟩ := next i (by simp) s g (stay _)
    have rest := fun j (hj : j ∈ xs) t (gt : Good cs rs t) (l : Grows (f s i) t) =>
      next j (by simp [hj]) t gt (chain b l)
    intro j hj
    rcases List.mem_cons.mp hj with rfl|old
    · exact persist (batch f a rest).2 _ (now _ (by simp) _ g (stay _))
    exact ih a rest (fun j hj t gt l => now j (by simp [hj]) t gt (chain b l)) _ old

theorem assign (v : Depth.Valid cs) (g : Good cs rs s)
    (ready : ∀ i ∈ xs, i < cs.length ∧ i ∈ s.done) :
    Good cs rs (xs.foldl allocate s) ∧ Grows s (xs.foldl allocate s) ∧
      ∀ i ∈ xs, i ∈ (xs.foldl allocate s).order := by
  have h := fun i (hi : i ∈ xs) t (gt : Good cs rs t) (l : Grows s t) =>
    link v gt (ready i hi).1 (l.1 _ (ready i hi).2)
  have next := fun i hi t gt l => And.intro (h i hi t gt l).1 (h i hi t gt l).2.1
  obtain ⟨a,b⟩ := batch _ g next
  exact ⟨a,b,each _ g next (fun a i => i ∈ a.order) (fun l => l.2)
    (fun i hi t gt l => (h i hi t gt l).2.2)⟩

theorem visit (v : Depth.Valid cs) (g : Good cs rs s) (hi : i < cs.length)
    (live : Reach cs rs i) (zero : Nat → Bool) (fuel : Nat) (bound : cs.length ≤ i + fuel)
    (pre : Bool) :
    let t := walk cs zero fuel pre s i
    Good cs rs t ∧ Grows s t ∧ (pre = false → i ∈ t.done) := by
  induction fuel generalizing i s pre with
  | zero => omega
  | succ fuel ih =>
    unfold walk
    split
    · exact ⟨g,stay _,fun _ => by assumption⟩
    let rev := (edges cs i).reverse
    have child := fun j (hj : j ∈ rev) => forward v hi (List.mem_reverse.mp hj)
    have step := fun j (hj : j ∈ rev) a (ga : Good cs rs a) p =>
      ih ga (child j hj).2 (.edge live (listed hi) (List.mem_reverse.mp hj))
        (by have := (child j hj).1; omega) p
    let first := fun a j => walk cs zero fuel (zero j == false) a j
    let t := rev.foldl first s
    let a := if (pre || zero i) && !(s.pre.contains i) then {t with pre := i :: t.pre} else s
    have before : Good cs rs a ∧ Grows s a := by
      unfold a
      split
      · obtain ⟨gt,l⟩ := batch (xs := rev) first g (fun j hj b gb _ =>
          ⟨(step j hj b gb _).1,(step j hj b gb _).2.1⟩)
        exact ⟨⟨gt.live,gt.children,gt.finished,gt.once,gt.later⟩,l⟩
      exact ⟨g,stay _⟩
    have next := fun j (hj : j ∈ rev) b (gb : Good cs rs b) (_ : Grows a b) =>
      And.intro (step j hj b gb false).1 (step j hj b gb false).2.1
    obtain ⟨gb,l⟩ := batch _ before.1 next
    have done := each _ before.1 next (fun b j => j ∈ b.done) (fun e => e.1)
      (fun j hj b gb _ => (step j hj b gb false).2.2 rfl)
    obtain ⟨gu,m,ready⟩ := assign (xs := rev) v gb (fun j hj => ⟨(child j hj).2,done j hj⟩)
    have total := chain before.2 (chain l m)
    cases pre
    · refine ⟨⟨?_,?_,fun j h => List.mem_cons_of_mem _ (gu.finished j h),gu.once,gu.later⟩,
        ⟨fun _ h => List.mem_cons_of_mem _ (total.1 _ h),total.2⟩,fun _ => by simp⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|old
        · exact live
        exact gu.live _ old
      intro j hj
      rcases List.mem_cons.mp hj with rfl|old
      · exact fun k hk => ready k (List.mem_reverse.mpr hk)
      exact gu.children _ old
    exact ⟨before.1,before.2,by simp⟩

def starts (cs : List Record) (rs : List Nat) := ∀ i ∈ rs, i < cs.length

theorem rootPass (v : Depth.Valid cs) (r : starts cs rs) (zero : Nat → Bool) :
    Good cs rs (run cs rs zero) ∧ ∀ i ∈ rs, i ∈ (run cs rs zero).order := by
  let w := walk cs zero cs.length
  let f := fun a i => w false (w true a i) i
  have e : Good cs rs empty := by constructor <;> simp [empty]
  have root : ∀ i ∈ rs, ∀ t, Good cs rs t →
      Good cs rs (f t i) ∧ Grows t (f t i) ∧ i ∈ (f t i).done := by
    intro i hi a ga
    have p := visit v ga (r _ hi) (.root hi) zero cs.length (by omega) true
    have q := visit v p.1 (r _ hi) (.root hi) zero cs.length (by omega) false
    exact ⟨q.1,chain p.2.1 q.2.1,q.2.2 rfl⟩
  have next := fun i (hi : i ∈ rs) a ga (_ : Grows empty a) =>
    And.intro (root i hi a ga).1 (root i hi a ga).2.1
  have g := (batch f e next).1
  have done := each f e next (fun b j => j ∈ b.done) (fun l => l.1)
    (fun i hi a ga _ => (root i hi a ga).2.2)
  have h := assign (xs := rs) v g (fun i hi => ⟨r i hi,done i hi⟩)
  exact ⟨h.1,h.2.2⟩

theorem reachBound (v : Depth.Valid cs) (r : starts cs rs) (h : Reach cs rs i) :
    i < cs.length := by
  induction h with
  | root h => exact r _ h
  | edge _ a b _ => exact (v _ (Depth.listed a) _ b).2

theorem exactDomain (v : Depth.Valid cs) (r : starts cs rs) (zero : Nat → Bool) :
    i ∈ (run cs rs zero).order ↔ Reach cs rs i := by
  obtain ⟨g,roots⟩ := rootPass v r zero
  refine ⟨fun h => g.live _ (g.finished _ h),?_⟩
  intro h
  induction h with
  | root h => exact roots _ h
  | edge _ a b ih => exact g.children _ (g.finished _ ih) _ (by simpa [edges,cell,a])

theorem lookup (xs : List Nat) (i offset : Nat) :
    (xs.zipIdx offset).lookup i =
      if i ∈ xs then some (xs.idxOf i + offset) else none := by
  induction xs generalizing offset with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = i
    · subst x; simp
    simp [List.lookup,List.zipIdx_cons,ih,List.idxOf_cons,eq,Ne.symm eq]
    split <;> simp_all
    split <;> simp <;> omega

theorem seenIff : seen xs.zipIdx i = true ↔ i ∈ xs := by
  simp only [seen,lookup]
  split <;> simp_all

theorem position (h : i ∈ xs) : slot xs.zipIdx i = xs.idxOf i := by
  simp [slot,lookup,h]

def rewrite (cs : List Record) (xs : List Nat) := xs.map (fun i => move xs.zipIdx (cell cs i))

theorem mapped (h : i ∈ xs) :
    (rewrite cs xs)[slot xs.zipIdx i]? = some (move xs.zipIdx (cell cs i)) := by
  rw [position h,rewrite,List.getElem?_map,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)]
  simp [List.getElem_idxOf]

theorem plain (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (g : Good cs rs s) : Depth.Plain (rewrite cs s.order) := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  exact p (cell cs i) (List.mem_iff_getElem?.mpr ⟨i,listed (reachBound v r (g.live _ (g.finished _ hi)))⟩)

theorem locate {c : Record} (g : Good cs rs s) (hc : (c,i) ∈ (rewrite cs s.order).zipIdx) :
    ∃ j ∈ s.order, slot s.order.zipIdx j = i ∧ c = move s.order.zipIdx (cell cs j) := by
  have atI := Reindex.listed hc
  rw [rewrite,List.getElem?_map] at atI
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp atI
  have mem := List.mem_iff_getElem?.mpr ⟨i,hj⟩
  refine ⟨_,mem,?_,rfl⟩
  rw [position mem]
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact g.once.idxOf_getElem _ _

theorem valid (g : Good cs rs s) : Depth.Valid (rewrite cs s.order) := by
  rintro ⟨c,i⟩ hc j hj
  obtain ⟨k,hk,rfl,rfl⟩ := locate g hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  have mem := g.children _ (g.finished _ hk) _ hl
  simp only [position hk,position mem,rewrite,List.length_map]
  exact ⟨g.later _ hk _ hl,List.idxOf_lt_length_of_mem mem⟩

theorem origin (v : Depth.Valid cs) (r : starts cs rs) (zero : Nat → Bool)
    (h : Reach cs rs i) : i ∈ incoming cs rs (run cs rs zero).order.zipIdx := by
  cases h with
  | root hi => exact List.mem_append_left _ hi
  | edge parent a b =>
    have seen := seenIff.mpr ((exactDomain v r zero).mpr parent)
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,activeIff.mpr ⟨a,reachBound v r parent,seen⟩,b⟩)

theorem certificate (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (zero : Nat → Bool) :
    let xs := (run cs rs zero).order
    Valid cs (rewrite cs xs) rs (rs.map (slot xs.zipIdx)) xs.zipIdx := by
  obtain ⟨g,roots⟩ := rootPass v r zero
  refine ⟨ne,v,p,valid g,plain v p r g,fun i hi => ⟨r _ hi,seenIff.mpr (roots _ hi)⟩,
    rfl,?_,?_,?_⟩
  · rintro ⟨c,i⟩ hi seen
    have mem := seenIff.mp seen
    have eq : cell cs i = c := by simp [cell,Reindex.listed hi]
    refine ⟨fun j hj => seenIff.mpr (g.children _ (g.finished _ mem) j ?_),?_⟩
    · simpa [edges,eq] using hj
    simpa [eq] using mapped (cs := cs) mem
  · rintro ⟨c,i⟩ hi
    have mem := seenIff.mp (activeIff.mp hi).2.2
    exact origin v r zero (g.live _ (g.finished _ mem))
  · rintro ⟨c,i⟩ hi
    obtain ⟨j,hj,eq,_⟩ := locate g hi
    have b := reachBound v r (g.live _ (g.finished _ hj))
    exact List.mem_map.mpr ⟨_,activeIff.mpr ⟨listed b,b,seenIff.mpr hj⟩,eq⟩

def reorder (cs : List Record) (rs : List Nat) (zero : Nat → Bool) :=
  let xs := (run cs rs zero).order
  (rs.map (slot xs.zipIdx),rewrite cs xs)

theorem accepts (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (zero : Nat → Bool) :
    let pair := reorder cs rs zero
    verify cs pair.2 rs pair.1 (run cs rs zero).order.zipIdx = true :=
  validIff.mpr (certificate v p r ne zero)

theorem nonempty (v : Depth.Valid cs) (r : starts cs rs) (ne : rs ≠ [])
    (zero : Nat → Bool) : 0 < (reorder cs rs zero).2.length := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  simpa [reorder,rewrite] using List.length_pos_of_mem ((rootPass v r zero).2 i hi)

def encode (cs : List Record) (rs : List Nat) (zero : Nat → Bool)
    (k : Frames.Kind) (crc : Bool) :=
  let pair := reorder cs rs zero
  Width.encode k crc pair.1 pair.2

theorem output (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (zero : Nat → Bool) (k : Frames.Kind) (crc : Bool)
    (w z : Nat) (f : Frames.fits k w z rs cs) :
    let pair := reorder cs rs zero
    let widths := Width.selected k pair.1 pair.2
    let dst := encode cs rs zero k crc
    Inverse.Bytes dst ∧ Frames.read k crc widths.1 widths.2 dst = some pair ∧
      dst.length ≤ (Frames.write k crc w z rs cs).length := by
  have h := certificate v p r ne zero
  have fit := Width.usable h f (nonempty v r ne zero)
  have le := Width.shortest (Frames.transfers h f) crc
  have bound := Frames.frameBound h k crc w z
  exact ⟨Frames.output fit crc,Frames.reads fit crc,
    Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _) bound)⟩

theorem ordered (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (zero : Nat → Bool) (k : Frames.Kind) (crc : Bool)
    (w z : Nat) (f : Frames.fits k w z rs cs)
    (hash : Roots.Hash) (b : Nat) (yes : Graph.judge rs cs b = some true) :
    let pair := reorder cs rs zero
    let widths := Width.selected k pair.1 pair.2
    Frames.approved k crc widths.1 widths.2 b hash (encode cs rs zero k crc) =
      some (rs.map (Depth.value cs hash)) :=
  Width.preserved (certificate v p r ne zero) f (nonempty v r ne zero) hash b yes crc

end Cells.Visit

#print axioms Cells.Visit.stay
#print axioms Cells.Visit.chain
#print axioms Cells.Visit.listed
#print axioms Cells.Visit.forward
#print axioms Cells.Visit.link
#print axioms Cells.Visit.batch
#print axioms Cells.Visit.each
#print axioms Cells.Visit.assign
#print axioms Cells.Visit.visit
#print axioms Cells.Visit.rootPass
#print axioms Cells.Visit.reachBound
#print axioms Cells.Visit.exactDomain
#print axioms Cells.Visit.lookup
#print axioms Cells.Visit.seenIff
#print axioms Cells.Visit.position
#print axioms Cells.Visit.mapped
#print axioms Cells.Visit.plain
#print axioms Cells.Visit.locate
#print axioms Cells.Visit.valid
#print axioms Cells.Visit.origin
#print axioms Cells.Visit.certificate
#print axioms Cells.Visit.accepts
#print axioms Cells.Visit.nonempty
#print axioms Cells.Visit.output
#print axioms Cells.Visit.ordered


namespace Cells.Weight
open Visit

abbrev Weights := Nat → Nat
def put (f : Weights) (i a : Nat) : Weights := fun j => if j = i then a else f j
def total (f : Weights) (xs : List Nat) := (xs.map f).sum

-- A row's quotas use the original fanout as a fixed denominator.
def quota (d : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n+1 => a/d + quota d (a+1) n

-- Keep the small weight sum and each exceptional edge in reference order.
-- A repeated index can occur more than once, even in different classes.
def partition (f : Weights) (d : Nat) : Nat → List Nat → Nat × List Nat
  | _, [] => (0,[])
  | a, i::xs =>
    let (cost,heavy) := partition f d (a+1) xs
    if f i ≤ a/d then (f i + cost,heavy) else (cost,i::heavy)

def trim (d : Nat) : Weights → Nat → List Nat → Weights
  | f, _, [] => f
  | f, a, i::xs => trim d (put f i (min (f i) (a/d))) (a+1) xs

def limit (f : Weights) (xs : List Nat) :=
  let (cost,heavy) := partition f xs.length 63 xs
  trim heavy.length f (63-cost) heavy

variable {a d i j n : Nat} {xs : List Nat} {f g : Weights} {cs : List Record}

theorem quotas (small : d ≤ 4) (pos : 0 < d) (a : Nat) : quota d a d = a := by
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> simp [quota] <;> omega

theorem sumLe (le : ∀ i, g i ≤ f i) (xs : List Nat) : total g xs ≤ total f xs := by
  unfold total
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (le i) ih

theorem classified (f : Weights) (d a : Nat) (xs : List Nat) :
    let pair := partition f d a xs
    pair.1 ≤ quota d a xs.length ∧ pair.2.length ≤ xs.length ∧
      ∀ g : Weights, (∀ i, g i ≤ f i) → total g xs ≤ pair.1 + total g pair.2 := by
  induction xs generalizing a with
  | nil => simp [partition,quota,total]
  | cons i xs ih =>
    specialize ih (a+1)
    simp only [partition,List.length_cons,quota]
    split
    · refine ⟨Nat.add_le_add (by assumption) ih.1,by have := ih.2.1; simp;omega,?_⟩
      intro g le
      have sub := ih.2.2 g le
      simp only [total,List.map_cons,List.sum_cons] at *
      have := le i
      omega
    refine ⟨Nat.le_trans ih.1 (Nat.le_add_left _ _),by simpa using ih.2.1,?_⟩
    intro g le
    have sub := ih.2.2 g le
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem trimmed (d : Nat) (f : Weights) (a : Nat) (xs : List Nat) :
    let g := trim d f a xs
    (∀ i, g i ≤ f i) ∧ total g xs ≤ quota d a xs.length := by
  induction xs generalizing f a with
  | nil => simp [trim,total,quota]
  | cons i xs ih =>
    specialize ih (put f i (min (f i) (a/d))) (a+1)
    simp only [trim,List.length_cons,quota]
    constructor
    · intro j
      apply Nat.le_trans (ih.1 j)
      simp [put]
      split
      · subst j; exact Nat.min_le_left _ _
      exact Nat.le_refl _
    have head := ih.1 i
    simp only [put,ite_true] at head
    exact Nat.add_le_add (Nat.le_trans head (Nat.min_le_right _ _)) ih.2

theorem cost (f : Weights) (small : xs.length ≤ 4) :
    (partition f xs.length 63 xs).1 ≤ 63 := by
  have h := (classified f xs.length 63 xs).1
  by_cases empty : xs.length = 0
  · rw [empty,quota] at h
    rw [empty];omega
  rw [quotas small (by omega)] at h
  exact h

theorem decreases (f : Weights) (xs : List Nat) (i : Nat) : limit f xs i ≤ f i :=
  (trimmed _ f _ _).1 i

theorem budget (f : Weights) (small : xs.length ≤ 4) : total (limit f xs) xs ≤ 63 := by
  let pair := partition f xs.length 63 xs
  have h := classified f xs.length 63 xs
  have le := h.2.2 (limit f xs) (decreases f xs)
  have used : pair.1 ≤ 63 := cost f small
  have short := Nat.le_trans h.2.1 small
  have cut : total (limit f xs) pair.2 ≤ quota pair.2.length (63-pair.1) pair.2.length :=
    (trimmed _ _ _ _).2
  apply Nat.le_trans le
  change pair.1 + total (limit f xs) pair.2 ≤ 63
  by_cases e : pair.2.length = 0
  · rw [e,quota] at cut
    omega
  have len : pair.2.length ≤ 4 := short
  rw [quotas len (by omega)] at cut
  omega

-- Source rows are numbered in wire order, the reverse of the native
-- import table. Iterate toward parents for seeding and the final pass.
def seed (cs : List Record) (i : Nat) (f : Weights) :=
  put f i (min 255 (1 + total f (edges cs i)))

def initial (cs : List Record) := (List.range cs.length).foldr (seed cs) (fun _ => 0)

def restrict (cs : List Record) (f : Weights) (i : Nat) := limit f (edges cs i)
def caps (cs : List Record) (f : Weights) := (List.range cs.length).foldl (restrict cs) f

def settle (cs : List Record) (i : Nat) (f : Weights) :=
  let sum := 1 + total f (edges cs i)
  put f i (if sum ≤ f i then sum else 0)

def final (cs : List Record) (f : Weights) := (List.range cs.length).foldr (settle cs) f
def labels (cs : List Record) := fun i => final cs (caps cs (initial cs)) i == 0

def Fanout (cs : List Record) := ∀ i < cs.length, (edges cs i).length ≤ 4
def Safe (cs : List Record) (f : Weights) := ∀ i < cs.length, total f (edges cs i) ≤ 63

theorem fanout {k : Frames.Kind} {rs : List Nat} {w z : Nat}
    (f : Frames.fits k w z rs cs) : Fanout cs := by
  obtain ⟨_,_,_,_,_,_,_,_,rows⟩ := f.1
  exact fun i hi => (rows _ (List.mem_iff_getElem?.mpr ⟨i,Visit.listed hi⟩)).1.1

theorem drop (cs : List Record) (xs : List Nat) (f : Weights) (i : Nat) :
    xs.foldl (restrict cs) f i ≤ f i := by
  induction xs generalizing f with
  | nil => exact Nat.le_refl _
  | cons j xs ih => exact Nat.le_trans (ih _) (decreases f (edges cs j) i)

theorem applied (cs : List Record) (xs : List Nat) (f : Weights) (hi : i ∈ xs)
    (small : (edges cs i).length ≤ 4) :
    total (xs.foldl (restrict cs) f) (edges cs i) ≤ 63 := by
  induction xs generalizing f with
  | nil => contradiction
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl|old
    · exact Nat.le_trans (sumLe (drop cs xs _ ) _) (budget f small)
    exact ih _ old

theorem limited (f : Weights) (small : Fanout cs) : Safe cs (caps cs f) :=
  fun i hi => applied cs _ f (List.mem_range.mpr hi) (small i hi)

theorem lower (cs : List Record) (i : Nat) (f : Weights) (j : Nat) :
    settle cs i f j ≤ f j := by
  unfold settle put
  split
  · subst j
    split <;> omega
  exact Nat.le_refl _

theorem reduced (cs : List Record) (xs : List Nat) (f : Weights) (i : Nat) :
    xs.foldr (settle cs) f i ≤ f i := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons j xs ih => exact Nat.le_trans (lower cs j _ i) ih

theorem safe (f : Weights) (small : Fanout cs) : Safe cs (final cs (caps cs f)) :=
  fun i hi => Nat.le_trans (sumLe (reduced cs _ _ ) _) (limited f small i hi)

-- Weights computed at a row never change at later (lower-index) steps.
theorem untouched (step : Nat → Weights → Weights)
    (locality : ∀ j f i, j ≠ i → step j f i = f i)
    (xs : List Nat) (f : Weights) (absent : i ∉ xs) : xs.foldr step f i = f i := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.foldr_cons,locality j _ _ (by rintro rfl; simp at absent)]
    exact ih (fun h => absent (by simp [h]))

theorem recurrence (v : Depth.Valid cs)
    (fn : Nat → Nat → Nat)
    (step : Nat → Weights → Weights)
    (eq : ∀ i f, step i f = put f i (fn (f i) (total f (edges cs i))))
    (xs : List Nat) (asc : xs.Pairwise (· < ·)) (f : Weights)
    (hi : i < cs.length) (mem : i ∈ xs) :
    let g := xs.foldr step f
    g i = fn (f i) (total g (edges cs i)) := by
  have locality : ∀ j f i, j ≠ i → step j f i = f i := by
    intro j a k ne
    simp [eq,put,Ne.symm ne]
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    obtain ⟨ord,rest⟩ := List.pairwise_cons.mp asc
    have le : j ≤ i := by
      rcases List.mem_cons.mp mem with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_of_lt (ord _ h)
    let g := xs.foldr step f
    have same : total (step j g) (edges cs i) = total g (edges cs i) := by
      unfold total
      rw [List.map_congr_left (g := g) (fun k hk =>
        locality j g k (Nat.ne_of_lt (Nat.lt_of_le_of_lt le (Visit.forward v hi hk).1)))]
    change step j g i = fn (f i) (total (step j g) (edges cs i))
    rw [same]
    rcases List.mem_cons.mp mem with rfl|h
    · have absent : i ∉ xs := fun contra => Nat.lt_irrefl _ (ord i contra)
      have unchanged : g i = f i := untouched step locality _ f absent
      rw [eq]
      simp [put,unchanged]
    rw [locality j g i (Nat.ne_of_lt (ord i h))]
    exact ih rest h

theorem seedEq (v : Depth.Valid cs) (hi : i < cs.length) :
    initial cs i = min 255 (1 + total (initial cs) (edges cs i)) :=
  recurrence v (fun _ x => min 255 (1+x)) (seed cs) (fun _ _ => rfl)
    _ List.pairwise_lt_range _ hi (List.mem_range.mpr hi)

theorem finishEq (v : Depth.Valid cs) (hi : i < cs.length) (f : Weights) :
    let sum := 1 + total (final cs f) (edges cs i)
    final cs f i = if sum ≤ f i then sum else 0 :=
  recurrence v (fun cap x => if 1+x ≤ cap then 1+x else 0) (settle cs) (fun _ _ => rfl)
    _ List.pairwise_lt_range _ hi (List.mem_range.mpr hi)

theorem seedRange (v : Depth.Valid cs) (hi : i < cs.length) :
    0 < initial cs i ∧ initial cs i ≤ 255 := by
  rw [seedEq v hi]
  omega

theorem sumBound (f : Weights) (n : Nat) (xs : List Nat) (bound : ∀ i ∈ xs, f i ≤ n) :
    total f xs ≤ xs.length*n := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (bound i (by simp)) (ih (fun j hj => bound j (by simp [hj])))

theorem rawBound (v : Depth.Valid cs) (small : Fanout cs) (hi : i < cs.length) :
    1 + total (initial cs) (edges cs i) ≤ 1021 := by
  have := sumBound (initial cs) 255 (edges cs i) (fun _ h =>
    (seedRange v (Visit.forward v hi h).2).2)
  specialize small i hi
  omega

theorem capRange (v : Depth.Valid cs) (hi : i < cs.length) :
    caps cs (initial cs) i ≤ 255 :=
  Nat.le_trans (drop cs _ _ i) (seedRange v hi).2

theorem childBound (small : Fanout cs) (hi : i < cs.length) (f : Weights) :
    1 + total (final cs (caps cs f)) (edges cs i) ≤ 64 := by
  have := safe f small i hi
  omega

theorem byteRange (v : Depth.Valid cs) (small : Fanout cs) (hi : i < cs.length) (f : Weights) :
    final cs (caps cs f) i ≤ 64 := by
  rw [finishEq v hi]
  have := childBound small hi f
  split <;> omega

theorem zeroIff (v : Depth.Valid cs) (hi : i < cs.length) :
    labels cs i = true ↔
      caps cs (initial cs) i < 1 + total (final cs (caps cs (initial cs))) (edges cs i) := by
  unfold labels
  rw [finishEq v hi]
  split <;> simp <;> omega

theorem prefixBound (cs : List Record) (small : Fanout cs) (hi : i < cs.length)
    (f : Weights) (xs ys : List Nat) (split : xs ++ ys = edges cs i) :
    1 + total (final cs (caps cs f)) xs ≤ 64 := by
  have h := childBound small hi f
  rw [←split] at h
  simp only [total,List.map_append,List.sum_append] at h ⊢
  omega

variable {rs : List Nat}
theorem checked (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) :
    let pair := reorder cs rs (labels cs)
    Reindex.Valid cs pair.2 rs pair.1 (run cs rs (labels cs)).order.zipIdx :=
  certificate v p r ne _

theorem output (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (f : Frames.fits k w z rs cs) :
    let pair := reorder cs rs (labels cs)
    let widths := Width.selected k pair.1 pair.2
    let dst := Visit.encode cs rs (labels cs) k crc
    Safe cs (final cs (caps cs (initial cs))) ∧
    Inverse.Bytes dst ∧ Frames.read k crc widths.1 widths.2 dst = some pair ∧
    dst.length ≤ (Frames.write k crc w z rs cs).length :=
  ⟨safe _ (fanout f),Visit.output v p r ne _ k crc w z f⟩

theorem ordered (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (f : Frames.fits k w z rs cs) (hash : Roots.Hash) (b : Nat)
    (yes : Graph.judge rs cs b = some true) :
    let pair := reorder cs rs (labels cs)
    let widths := Width.selected k pair.1 pair.2
    Frames.approved k crc widths.1 widths.2 b hash (Visit.encode cs rs (labels cs) k crc) =
      some (rs.map (Depth.value cs hash)) :=
  Visit.ordered v p r ne _ k crc w z f hash b yes

end Cells.Weight

namespace Cells.Weight
structure Cached where
  data : List Nat
  fallback : Weights

def cache (n : Nat) (f : Weights) : Cached := ⟨(List.range n).map f,f⟩
def read (c : Cached) (i : Nat) := match c.data[i]? with | some x => x | none => c.fallback i
theorem readCache (n : Nat) (f : Weights) : read (cache n f) = f := by
  funext i
  by_cases h : i < n
  · simp [read,cache,h]
  simp [read,cache,h]

def right (n : Nat) (step : Nat → Weights → Weights) (xs : List Nat) (f : Cached) :=
  xs.foldr (fun i c => cache n (step i (read c))) f

def left (n : Nat) (step : Weights → Nat → Weights) (xs : List Nat) (f : Cached) :=
  xs.foldl (fun c i => cache n (step (read c) i)) f

theorem rightEq (n : Nat) (step : Nat → Weights → Weights) (xs : List Nat) (f : Cached) :
    read (right n step xs f) = xs.foldr step (read f) := by
  unfold right
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.foldr_cons,readCache,ih]

theorem leftEq (n : Nat) (step : Weights → Nat → Weights) (xs : List Nat) (f : Cached) :
    read (left n step xs f) = xs.foldl step (read f) := by
  unfold left
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih => simp only [List.foldl_cons,ih,readCache]

def stages (cs : List Record) :=
  let n := cs.length
  let xs := List.range n
  let a := right n (seed cs) xs (cache n (fun _ => 0))
  let b := left n (restrict cs) xs a
  let c := right n (settle cs) xs b
  (read a,read b,read c)

theorem stagesEq (cs : List Record) : stages cs =
    (initial cs,caps cs (initial cs),final cs (caps cs (initial cs))) := by
  simp only [stages, rightEq,leftEq,readCache,initial,caps,final]
end Cells.Weight

#print axioms Cells.Weight.quotas
#print axioms Cells.Weight.sumLe
#print axioms Cells.Weight.classified
#print axioms Cells.Weight.trimmed
#print axioms Cells.Weight.cost
#print axioms Cells.Weight.decreases
#print axioms Cells.Weight.budget
#print axioms Cells.Weight.fanout
#print axioms Cells.Weight.drop
#print axioms Cells.Weight.applied
#print axioms Cells.Weight.limited
#print axioms Cells.Weight.lower
#print axioms Cells.Weight.reduced
#print axioms Cells.Weight.safe
#print axioms Cells.Weight.untouched
#print axioms Cells.Weight.recurrence
#print axioms Cells.Weight.seedEq
#print axioms Cells.Weight.finishEq
#print axioms Cells.Weight.seedRange
#print axioms Cells.Weight.sumBound
#print axioms Cells.Weight.rawBound
#print axioms Cells.Weight.capRange
#print axioms Cells.Weight.childBound
#print axioms Cells.Weight.byteRange
#print axioms Cells.Weight.zeroIff
#print axioms Cells.Weight.prefixBound
#print axioms Cells.Weight.checked
#print axioms Cells.Weight.output
#print axioms Cells.Weight.ordered
#print axioms Cells.Weight.readCache
#print axioms Cells.Weight.rightEq
#print axioms Cells.Weight.leftEq
#print axioms Cells.Weight.stagesEq


namespace Cells.Import
open Visit Reindex

-- Each completed index is prepended, so the wire order reverses
-- depth-first postorder. Classify equal contents in that order below.
def dfs (cs : List Record) : Nat → State → Nat → State
  | 0, s, _ => s
  | fuel+1, s, i =>
    if i ∈ s.order then s else
    let t := (edges cs i).foldl (dfs cs fuel) s
    allocate {t with done := i :: t.done} i

def walk (cs : List Record) (rs : List Nat) := rs.foldl (dfs cs cs.length) empty
def post (cs : List Record) (rs : List Nat) :=
  let xs := (walk cs rs).order
  (rs.map (slot xs.zipIdx),Visit.rewrite cs xs)

variable {cs ds : List Record} {rs ss xs : List Nat} {s : State} {i j : Nat}
  {t : Table}

theorem step (v : Depth.Valid cs) (g : Good cs rs s) (hi : i < cs.length)
    (live : Reach cs rs i) (fuel : Nat) (bound : cs.length ≤ i + fuel) :
    let t := dfs cs fuel s i
    Good cs rs t ∧ Grows s t ∧ i ∈ t.order := by
  induction fuel generalizing i s with
  | zero => omega
  | succ fuel ih =>
    unfold dfs
    split
    · exact ⟨g,stay _,by assumption⟩
    have child := fun j (hj : j ∈ edges cs i) a (ga : Good cs rs a) =>
      ih ga (Visit.forward v hi hj).2 (.edge live (Visit.listed hi) hj)
        (by have := (Visit.forward v hi hj).1; omega)
    have next := fun j hj a ga (_ : Grows s a) =>
      And.intro (child j hj a ga).1 (child j hj a ga).2.1
    obtain ⟨gt,l⟩ := batch _ g next
    have ready := each _ g next (fun b j => j ∈ b.order) (fun e => e.2)
      (fun j hj b gb _ => (child j hj b gb).2.2)
    let t := (edges cs i).foldl (dfs cs fuel) s
    have gd : Good cs rs {t with done := i :: t.done} := by
      refine ⟨?_,?_,fun j h => List.mem_cons_of_mem _ (gt.finished j h),gt.once,gt.later⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|old
        · exact live
        exact gt.live _ old
      intro j hj
      rcases List.mem_cons.mp hj with rfl|old
      · exact ready
      exact gt.children _ old
    have h := link v gd hi (by simp)
    exact ⟨h.1,chain (t := {t with done := i :: t.done}) ⟨fun j hj => List.mem_cons_of_mem _ (l.1 j hj),l.2⟩ h.2.1,h.2.2⟩

theorem roots (v : Depth.Valid cs) (r : starts cs rs) :
    Good cs rs (walk cs rs) ∧ ∀ i ∈ rs, i ∈ (walk cs rs).order := by
  have e : Good cs rs empty := by constructor <;> simp [empty]
  have h := fun i (hi : i ∈ rs) a (ga : Good cs rs a) =>
    step v ga (r _ hi) (.root hi) cs.length (by omega)
  have next := fun i hi a ga (_ : Grows empty a) => And.intro (h i hi a ga).1 (h i hi a ga).2.1
  exact ⟨(batch _ e next).1,each _ e next (fun b j => j ∈ b.order) (fun l => l.2)
    (fun i hi a ga _ => (h i hi a ga).2.2)⟩

theorem domain (v : Depth.Valid cs) (r : starts cs rs) :
    i ∈ (walk cs rs).order ↔ Reach cs rs i := by
  obtain ⟨g,root⟩ := roots v r
  refine ⟨fun h => g.live _ (g.finished _ h),?_⟩
  intro h
  induction h with
  | root h => exact root _ h
  | edge _ a b ih => exact g.children _ (g.finished _ ih) _ (by simpa [edges,cell,a])

theorem incomingOf (v : Depth.Valid cs) (r : starts cs rs)
    (seenAll : ∀ i, Reach cs rs i → seen t i = true) (h : Reach cs rs i) :
    i ∈ incoming cs rs t := by
  cases h with
  | root hi => exact List.mem_append_left _ hi
  | edge parent a b =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,activeIff.mpr ⟨a,reachBound v r parent,seenAll _ parent⟩,b⟩)

theorem postValid (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) :
    Valid cs (post cs rs).2 rs (post cs rs).1 (walk cs rs).order.zipIdx := by
  obtain ⟨g,root⟩ := roots v r
  refine ⟨ne,v,p,Visit.valid g,Visit.plain v p r g,
    fun i hi => ⟨r _ hi,seenIff.mpr (root _ hi)⟩,rfl,?_,?_,?_⟩
  · rintro ⟨c,i⟩ hi seen
    have mem := seenIff.mp seen
    have eq : cell cs i = c := by simp [cell,Reindex.listed hi]
    refine ⟨fun j hj => seenIff.mpr (g.children _ (g.finished _ mem) j ?_),?_⟩
    · simpa [edges,eq] using hj
    simpa [eq,post] using Visit.mapped (cs := cs) mem
  · rintro ⟨c,i⟩ hi
    have mem := seenIff.mp (activeIff.mp hi).2.2
    exact incomingOf v r (fun _ h => seenIff.mpr ((domain v r).mpr h))
      (g.live _ (g.finished _ mem))
  · rintro ⟨c,i⟩ hi
    obtain ⟨j,hj,eq,_⟩ := locate g hi
    have b := reachBound v r (g.live _ (g.finished _ hj))
    exact List.mem_map.mpr ⟨_,activeIff.mpr ⟨Visit.listed b,b,seenIff.mpr hj⟩,eq⟩

-- An exact structural key keeps both flags and the entire payload.
-- Child numbers are the representatives already chosen farther right.
abbrev Keys := Nat → Nat
def changeRefs (f : Keys) (c : Record) := {c with refs := c.refs.map f}
def row (cs : List Record) (f : Keys) (i : Nat) := changeRefs f (cell cs i)
def matchesLater (cs : List Record) (f : Keys) (i j : Nat) :=
  decide (i < j ∧ row cs f i = row cs f j)

def pick (cs : List Record) (f : Keys) (i : Nat) :=
  match (List.range cs.length).find? (matchesLater cs f i) with
  | none => i
  | some j => f j

def assignKey (cs : List Record) (i : Nat) (f : Keys) :=
  Weight.put f i (pick cs f i)

def keys (cs : List Record) :=
  Weight.read (Weight.right cs.length (assignKey cs) (List.range cs.length)
    (Weight.cache cs.length id))

variable {f : Keys}

theorem unchanged (v : Depth.Valid cs) (hi : i < cs.length) (le : j ≤ i)
    (f : Keys) (a : Nat) : row cs (Weight.put f j a) i = row cs f i := by
  have same : (edges cs i).map (Weight.put f j a) = (edges cs i).map f := by
    refine List.map_congr_left ?_
    intro k hk
    have := (Visit.forward v hi hk).1
    simp [Weight.put,show k ≠ j by omega]
  unfold edges at same
  simp [row,changeRefs,same]

theorem pickStable (v : Depth.Valid cs) (hi : i < cs.length) (le : j ≤ i)
    (f : Keys) (a : Nat) : pick cs (Weight.put f j a) i = pick cs f i := by
  have same : ∀ xs : List Nat, (∀ k ∈ xs, k < cs.length) →
      xs.find? (matchesLater cs (Weight.put f j a) i) = xs.find? (matchesLater cs f i) := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      have head : matchesLater cs (Weight.put f j a) i k = matchesLater cs f i k := by
        by_cases e : i < k
        · simp [matchesLater,unchanged v hi le,unchanged v (h k (by simp)) (by omega : j ≤ k)]
        simp [matchesLater,e]
      simp [List.find?_cons,head,ih (fun k hk => h k (by simp [hk]))]
  unfold pick
  rw [same _ (fun k hk => List.mem_range.mp hk)]
  split
  · rfl
  rename_i k found
  have hit := List.find?_some found
  simp [matchesLater] at hit
  simp [Weight.put,show k ≠ j by omega]

theorem keyEq (v : Depth.Valid cs) (hi : i < cs.length) : keys cs i = pick cs (keys cs) i := by
  have aux : ∀ xs : List Nat, xs.Pairwise (· < ·) → i ∈ xs →
      let g := xs.foldr (assignKey cs) id
      g i = pick cs g i := by
    intro xs asc mem
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      obtain ⟨ord,rest⟩ := List.pairwise_cons.mp asc
      have le : j ≤ i := by
        rcases List.mem_cons.mp mem with rfl|h
        · exact Nat.le_refl _
        exact Nat.le_of_lt (ord _ h)
      let g := xs.foldr (assignKey cs) id
      change Weight.put g j (pick cs g j) i = pick cs (Weight.put g j (pick cs g j)) i
      rw [pickStable v hi le]
      rcases List.mem_cons.mp mem with rfl|h
      · simp [Weight.put]
      simpa [Weight.put,show i ≠ j by have := ord _ h;omega] using ih rest h
  rw [keys,Weight.rightEq,Weight.readCache]
  exact aux _ List.pairwise_lt_range (List.mem_range.mpr hi)

theorem choice (v : Depth.Valid cs) (hi : i < cs.length) :
    (keys cs i = i ∧ ∀ j, i < j → j < cs.length → row cs (keys cs) i ≠ row cs (keys cs) j) ∨
      ∃ j, i < j ∧ j < cs.length ∧ row cs (keys cs) i = row cs (keys cs) j ∧
        keys cs i = keys cs j := by
  have eq := keyEq v hi
  unfold pick at eq
  split at eq
  · rename_i none
    exact Or.inl ⟨eq,fun j h b same => List.find?_eq_none.mp none j (List.mem_range.mpr b)
      (decide_eq_true ⟨h,same⟩)⟩
  rename_i j hit
  have e := List.find?_some hit
  simp [matchesLater] at e
  exact Or.inr ⟨j,e.1,List.mem_range.mp (List.mem_of_find?_eq_some hit),e.2,eq⟩

theorem representative {i : Nat} (v : Depth.Valid cs) (hi : i < cs.length) :
    let k := keys cs i
    i ≤ k ∧ k < cs.length ∧ keys cs k = k ∧ row cs (keys cs) i = row cs (keys cs) k ∧
      ∀ j, k < j → j < cs.length → row cs (keys cs) k ≠ row cs (keys cs) j := by
  rcases choice v hi with ⟨eq,h⟩|⟨j,lt,b,same,eq⟩
  · simp only [eq]
    exact ⟨Nat.le_refl _,hi,trivial,trivial,h⟩
  have h := representative v b
  rw [eq]
  exact ⟨Nat.le_trans (Nat.le_of_lt lt) h.1,h.2.1,h.2.2.1,
    same.trans h.2.2.2.1,h.2.2.2.2⟩
termination_by cs.length - i
decreasing_by omega

theorem exactKey (v : Depth.Valid cs) (hi : i < cs.length) (hj : j < cs.length) :
    keys cs i = keys cs j ↔ row cs (keys cs) i = row cs (keys cs) j := by
  obtain ⟨_,ai,_,si,mi⟩ := representative v hi
  obtain ⟨_,aj,_,sj,mj⟩ := representative v hj
  refine ⟨fun h => by rw [si,sj,h],fun h => ?_⟩
  have eq := si.symm.trans (h.trans sj)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt => mj _ lt ai eq.symm))
    (Nat.le_of_not_gt (fun lt => mi _ lt aj eq))

def kept (cs : List Record) := (List.range cs.length).filter (fun i => keys cs i == i)
def index (cs : List Record) (i : Nat) := (kept cs).idxOf (keys cs i)
def table (cs : List Record) := (List.range cs.length).map (fun i => (i,index cs i))
def compact (cs : List Record) := (kept cs).map (fun i => move (table cs) (cell cs i))
def merge (cs : List Record) (rs : List Nat) := (rs.map (slot (table cs)),compact cs)

theorem entry (hi : i < cs.length) :
    seen (table cs) i = true ∧ slot (table cs) i = index cs i := by
  have aux : ∀ xs : List Nat, i ∈ xs →
      (xs.map (fun k => (k,index cs k))).lookup i = some (index cs i) := by
    intro xs mem
    induction xs with
    | nil => contradiction
    | cons k xs ih =>
      by_cases h : k = i
      · simp [h]
      have old := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simp [List.lookup,ih old,show (i == k) = false by simp [Ne.symm h]]
  simp [table,seen,slot,aux _ (List.mem_range.mpr hi)]

theorem retainedIff : i ∈ kept cs ↔ i < cs.length ∧ keys cs i = i := by simp [kept]

theorem retained (v : Depth.Valid cs) (hi : i < cs.length) : keys cs i ∈ kept cs :=
  retainedIff.mpr ⟨(representative v hi).2.1,(representative v hi).2.2.1⟩

theorem ascending (cs : List Record) : (kept cs).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem before (a : i ∈ kept cs) (b : j ∈ kept cs) (lt : i < j) :
    (kept cs).idxOf i < (kept cs).idxOf j := by
  have x := List.idxOf_lt_length_of_mem a
  have y := List.idxOf_lt_length_of_mem b
  by_cases e : (kept cs).idxOf i = (kept cs).idxOf j
  · have bad := congrArg (fun k => (kept cs)[k]?) e
    simp [List.getElem?_eq_getElem x,List.getElem?_eq_getElem y,List.getElem_idxOf] at bad
    omega
  apply Nat.lt_of_not_ge
  intro le
  have bad := List.pairwise_iff_getElem.mp (ascending cs) _ _ y x (by omega)
  rw [List.getElem_idxOf,List.getElem_idxOf] at bad
  omega

theorem observe (v : Depth.Valid cs) (hi : i < cs.length) :
    move (table cs) (cell cs i) =
      changeRefs (fun j => (kept cs).idxOf j) (row cs (keys cs) i) := by
  have eq : (cell cs i).refs.map (slot (table cs)) =
      (cell cs i).refs.map ((fun j => (kept cs).idxOf j) ∘ keys cs) := by
    exact List.map_congr_left (fun _ h => (entry (Visit.forward v hi h).2).2)
  simp [move,changeRefs,row,List.map_map,eq]

theorem stored (v : Depth.Valid cs) (hi : i < cs.length) :
    (compact cs)[slot (table cs) i]? = some (move (table cs) (cell cs i)) := by
  have h := representative v hi
  rw [(entry hi).2,index,compact,List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (retained v hi)),
    List.getElem_idxOf,Option.map_some,observe v hi,observe v h.2.1,h.2.2.2.1]

theorem locate {c : Record} (hc : (c,i) ∈ (compact cs).zipIdx) :
    ∃ j ∈ kept cs, index cs j = i ∧ c = move (table cs) (cell cs j) := by
  have atI := Reindex.listed hc
  rw [compact,List.getElem?_map] at atI
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp atI
  have mem := List.mem_iff_getElem?.mpr ⟨i,hj⟩
  refine ⟨_,mem,?_,rfl⟩
  rw [index,(retainedIff.mp mem).2]
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have nodup : (kept cs).Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) (ascending cs)
  exact nodup.idxOf_getElem _ _

theorem valid (v : Depth.Valid cs) : Depth.Valid (compact cs) := by
  rintro ⟨c,i⟩ hc j hj
  obtain ⟨k,hk,rfl,rfl⟩ := locate hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  obtain ⟨b,eq⟩ := retainedIff.mp hk
  obtain ⟨lt,bl⟩ := Visit.forward v b hl
  have mem := retained v bl
  simp only [(entry bl).2,index,eq,compact,List.length_map]
  exact ⟨before hk mem (Nat.lt_of_lt_of_le lt (representative v bl).1),
    List.idxOf_lt_length_of_mem mem⟩

theorem plain (p : Depth.Plain cs) : Depth.Plain (compact cs) := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  exact p (cell cs i) (List.mem_iff_getElem?.mpr ⟨i,Visit.listed (retainedIff.mp hi).1⟩)

theorem mergedExactly (v : Depth.Valid cs) (hi : i < cs.length) (hj : j < cs.length) :
    slot (table cs) i = slot (table cs) j ↔ row cs (keys cs) i = row cs (keys cs) j := by
  rw [(entry hi).2,(entry hj).2,←exactKey v hi hj,index,index]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have x := List.idxOf_lt_length_of_mem (retained v hi)
  have y := List.idxOf_lt_length_of_mem (retained v hj)
  have same := congrArg (fun k => (kept cs)[k]?) e
  simpa [List.getElem?_eq_getElem x,List.getElem?_eq_getElem y,List.getElem_idxOf] using same

theorem distinct (v : Depth.Valid cs) : (compact cs).Nodup := by
  have nodup : (kept cs).Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) (ascending cs)
  rw [compact,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ nodup
  intro a b ha hb ne e
  apply ne
  obtain ⟨ba,fa⟩ := retainedIff.mp ha
  obtain ⟨bb,fb⟩ := retainedIff.mp hb
  have children : ∀ x ∈ edges cs a, ∀ y ∈ edges cs b,
      slot (table cs) x = slot (table cs) y → keys cs x = keys cs y := by
    intro x hx y hy eq
    have x' := (Visit.forward v ba hx).2
    have y' := (Visit.forward v bb hy).2
    exact (exactKey v x' y').mpr ((mergedExactly v x' y').mp eq)
  have aux : ∀ xs ys : List Nat, (∀ x ∈ xs, ∀ y ∈ ys,
      slot (table cs) x = slot (table cs) y → keys cs x = keys cs y) →
      xs.map (slot (table cs)) = ys.map (slot (table cs)) →
      xs.map (keys cs) = ys.map (keys cs) := by
    intro xs
    induction xs with
    | nil => intro ys h e; simpa using e
    | cons i xs ih =>
      rintro (_|⟨j,ys⟩) h eq
      · simp at eq
      simp only [List.map_cons,List.cons.injEq] at eq ⊢
      exact ⟨h i (by simp) j (by simp) eq.1,
        ih ys (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) eq.2⟩
  have eq : row cs (keys cs) a = row cs (keys cs) b := by
    simp only [move,Record.mk.injEq] at e
    simp only [row,changeRefs,Record.mk.injEq]
    exact ⟨e.1,e.2.1,e.2.2.1,aux _ _ children e.2.2.2⟩
  simpa [fa,fb] using (exactKey v ba bb).mpr eq

theorem mergeValid (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (live : ∀ i < cs.length, Reach cs rs i) :
    Valid cs (compact cs) rs (rs.map (slot (table cs))) (table cs) := by
  refine ⟨ne,v,p,valid v,plain p,fun i h => ⟨r i h,(entry (r i h)).1⟩,rfl,?_,?_,?_⟩
  · rintro ⟨c,i⟩ hi _
    have hc := Reindex.listed hi
    have b := (List.getElem?_eq_some_iff.mp hc).choose
    refine ⟨fun j hj => (entry (v _ hi j hj).2).1,?_⟩
    simpa [cell,hc] using stored v b
  · rintro ⟨c,i⟩ hi
    exact incomingOf v r (fun _ h => (entry (reachBound v r h)).1)
      (live _ (activeIff.mp hi).2.1)
  · rintro ⟨c,i⟩ hi
    obtain ⟨j,hj,eq,_⟩ := locate hi
    have b := (retainedIff.mp hj).1
    exact List.mem_map.mpr ⟨_,activeIff.mpr ⟨Visit.listed b,b,(entry b).1⟩,
      (entry b).2.trans eq⟩

def load (cs : List Record) (rs : List Nat) :=
  let q := post cs rs
  merge q.2 q.1

theorem loaded (h : Valid cs ds rs ss t) :
    Valid ds (compact ds) ss (ss.map (slot (table ds))) (table ds) := by
  have r := Graph.rootedIff.mp (Graph.targetRoots h)
  exact mergeValid h.dst h.dstPlain r.2 r.1 (fun _ b => noDead h b)

theorem noDuplicates (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) : (load cs rs).2.Nodup := distinct (postValid v p r ne).dst

theorem count (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) : (load cs rs).2.length ≤ cs.length := by
  have a := postValid v p r ne
  exact Nat.le_trans (bounded (loaded a)) (bounded a)

theorem rootsEq (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (hash : Roots.Hash) :
    rs.map (Depth.value cs hash) = (load cs rs).1.map (Depth.value (load cs rs).2 hash) := by
  have a := postValid v p r ne
  exact (Reindex.ordered a hash).trans (Reindex.ordered (loaded a) hash)

-- Compare class membership with an arbitrary supplied identity map.
-- The premise is local to this table and need not hold for an arbitrary hash.
def Compatible (cs : List Record) (f : Keys) : Prop :=
  ∀ i < cs.length, ∀ j < cs.length, f i = f j ↔ row cs f i = row cs f j

theorem structural (v : Depth.Valid cs) : Compatible cs (keys cs) :=
  fun _ a _ b => exactKey v a b

theorem childrenEq {f g : Keys} {xs ys : List Nat}
    (same : ∀ x ∈ xs, ∀ y ∈ ys, f x = f y ↔ g x = g y) :
    xs.map f = ys.map f ↔ xs.map g = ys.map g := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq]
      rw [same x (by simp) y (by simp),ih (fun a ha b hb => same a (by simp [ha]) b (by simp [hb]))]

theorem agrees {i j : Nat} (v : Depth.Valid cs) (ok : Compatible cs f)
    (hi : i < cs.length) (hj : j < cs.length) :
    f i = f j ↔ keys cs i = keys cs j := by
  have child : ∀ x ∈ edges cs i, ∀ y ∈ edges cs j, f x = f y ↔ keys cs x = keys cs y := by
    intro x hx y hy
    have a := Visit.forward v hi hx
    have b := Visit.forward v hj hy
    exact agrees v ok a.2 b.2
  rw [ok i hi j hj,exactKey v hi hj]
  have same := childrenEq child
  unfold edges at same
  simp only [row,changeRefs,Record.mk.injEq,same]
termination_by cs.length - i
decreasing_by omega

theorem classIff (v : Depth.Valid cs) (ok : Compatible cs f)
    (hi : i < cs.length) (hj : j < cs.length) :
    slot (table cs) i = slot (table cs) j ↔ f i = f j :=
  (mergedExactly v hi hj).trans ((exactKey v hi hj).symm.trans (agrees v ok hi hj).symm)

def encode (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :=
  let q := load cs rs
  Visit.encode q.2 q.1 (Weight.labels q.2) k crc

theorem output (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (f : Frames.fits k w z rs cs) :
    let q := load cs rs
    let pair := reorder q.2 q.1 (Weight.labels q.2)
    let widths := Width.selected k pair.1 pair.2
    let dst := encode cs rs k crc
    Inverse.Bytes dst ∧ Frames.read k crc widths.1 widths.2 dst = some pair ∧
    dst.length ≤ (Frames.write k crc w z rs cs).length := by
  have h := postValid v p r ne
  have u := loaded h
  have start := Graph.rootedIff.mp (Graph.targetRoots u)
  have g := Frames.transfers u (Frames.transfers h f)
  have result := Weight.output u.dst u.dstPlain start.2 start.1 k crc w z g
  have len := Frames.frameBound h k crc w z
  have mid := Frames.frameBound u k crc w z
  exact ⟨result.2.1,result.2.2.1,Nat.le_trans result.2.2.2
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) mid) (Nat.le_trans (Nat.le_add_right _ _) len))⟩

theorem ordered (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (f : Frames.fits k w z rs cs) (hash : Roots.Hash) (b : Nat)
    (yes : Graph.judge rs cs b = some true) :
    let q := load cs rs
    let pair := reorder q.2 q.1 (Weight.labels q.2)
    let widths := Width.selected k pair.1 pair.2
    Frames.approved k crc widths.1 widths.2 b hash (encode cs rs k crc) =
      some (rs.map (Depth.value cs hash)) := by
  have h := postValid v p r ne
  have u := loaded h
  have start := Graph.rootedIff.mp (Graph.targetRoots u)
  have g := Frames.transfers u (Frames.transfers h f)
  have ok := Graph.preserves u (Graph.preserves h yes)
  rw [rootsEq v p r ne hash]
  exact Weight.ordered u.dst u.dstPlain start.2 start.1 k crc w z g hash b ok

-- Materialize both the representative list and the slot table once.
def prepare (cs : List Record) :=
  let n := cs.length
  let f := Weight.right n (assignKey cs) (List.range n) (Weight.cache n id)
  let xs := (List.range n).filter (fun i => Weight.read f i == i)
  let t := (List.range n).map (fun i => (i,xs.idxOf (Weight.read f i)))
  (t,xs.map (fun i => move t (cell cs i)))

theorem prepareEq (cs : List Record) : prepare cs = (table cs,compact cs) := rfl

end Cells.Import

#print axioms Cells.Import.step
#print axioms Cells.Import.roots
#print axioms Cells.Import.domain
#print axioms Cells.Import.incomingOf
#print axioms Cells.Import.postValid
#print axioms Cells.Import.unchanged
#print axioms Cells.Import.pickStable
#print axioms Cells.Import.keyEq
#print axioms Cells.Import.choice
#print axioms Cells.Import.representative
#print axioms Cells.Import.exactKey
#print axioms Cells.Import.entry
#print axioms Cells.Import.retainedIff
#print axioms Cells.Import.retained
#print axioms Cells.Import.ascending
#print axioms Cells.Import.before
#print axioms Cells.Import.observe
#print axioms Cells.Import.stored
#print axioms Cells.Import.locate
#print axioms Cells.Import.valid
#print axioms Cells.Import.plain
#print axioms Cells.Import.mergedExactly
#print axioms Cells.Import.distinct
#print axioms Cells.Import.mergeValid
#print axioms Cells.Import.loaded
#print axioms Cells.Import.noDuplicates
#print axioms Cells.Import.count
#print axioms Cells.Import.rootsEq
#print axioms Cells.Import.structural
#print axioms Cells.Import.childrenEq
#print axioms Cells.Import.agrees
#print axioms Cells.Import.classIff
#print axioms Cells.Import.output
#print axioms Cells.Import.ordered
#print axioms Cells.Import.prepareEq


namespace Cells.Early
open Visit Reindex

-- The keys are names for structural classes. The order contains the
-- first completions, reversed. The hit list records every early return.
structure Memo where
  order : List Nat
  hits : List Nat

def empty : Memo := ⟨[],[]⟩

def walk (cs : List Record) (f : Nat → Nat) : Nat → Memo → Nat → Memo
  | 0, s, _ => s
  | fuel+1, s, i =>
    if f i ∈ s.order then ⟨s.order,f i :: s.hits⟩ else
    let t := (edges cs i).foldl (walk cs f fuel) s
    ⟨f i :: t.order,t.hits⟩

def run (cs : List Record) (rs : List Nat) (f : Nat → Nat) :=
  rs.foldl (walk cs f cs.length) empty

def add (i : Nat) (xs : List Nat) := if i ∈ xs then xs else i :: xs
def project (f : Nat → Nat) (xs : List Nat) := (xs.map f).foldr add []

def calls (s : Memo) (k : Nat) := s.order.count k + s.hits.count k
def children (ds : List Record) (s : Memo) (k : Nat) :=
  (s.order.flatMap (edges ds)).count k

structure Closed (ds : List Record) (s : Memo) : Prop where
  once : s.order.Nodup
  down : ∀ i ∈ s.order, ∀ j ∈ edges ds i, j ∈ s.order
  hit : ∀ i ∈ s.hits, i ∈ s.order

structure Change (ds : List Record) (s t : Memo) (xs : List Nat) : Prop where
  good : Closed ds t
  more : ∀ i ∈ s.order, i ∈ t.order
  used : ∀ i ∈ xs, i ∈ t.order
  new : ∀ i ∈ t.order, i ∈ s.order ∨ ∃ j ∈ xs, j ≤ i
  count : ∀ k, calls t k + children ds s k = calls s k + children ds t k + xs.count k

variable {cs ds es : List Record} {rs ss xs ys : List Nat} {s t u : Memo}
  {i j : Nat} {f : Nat → Nat} {a : State} {tab : Table}

theorem addMem : i ∈ add j xs ↔ i = j ∨ i ∈ xs := by
  unfold add
  split <;> simp_all <;> grind

theorem memProject : i ∈ project f xs ↔ i ∈ xs.map f := by
  unfold project
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.foldr_cons,addMem,ih,List.mem_cons]

theorem nothing (g : Closed ds s) : Change ds s s [] :=
  ⟨g,fun _ h => h,by simp,fun _ h => Or.inl h,by simp⟩

theorem join (h : Change ds s t xs) (k : Change ds t u ys) :
    Change ds s u (xs ++ ys) := by
  refine ⟨k.good,fun i hi => k.more i (h.more i hi),?_,?_,?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (fun a => k.more _ (h.used _ a)) (k.used i)
  · intro i hi
    rcases k.new _ hi with old|⟨j,hj,le⟩
    · rcases h.new _ old with a|⟨j,hj,le⟩
      · exact Or.inl a
      exact Or.inr ⟨_,List.mem_append_left _ hj,le⟩
    exact Or.inr ⟨_,List.mem_append_right _ hj,le⟩
  intro i
  rw [List.count_append]
  have := h.count i
  have := k.count i
  omega

theorem early (g : Closed ds s) (hit : i ∈ s.order) :
    Change ds s ⟨s.order,i :: s.hits⟩ [i] := by
  refine ⟨⟨g.once,g.down,?_⟩,fun _ h => h,?_,fun _ h => Or.inl h,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|old
    · exact hit
    exact g.hit _ old
  · simpa using hit
  intro k
  simp only [calls,children,List.count_cons,List.count_nil]
  omega

theorem insert (_g : Closed ds s) (fresh : i ∉ s.order)
    (later : ∀ j ∈ edges ds i, i < j) (h : Change ds s t (edges ds i)) :
    Change ds s ⟨i :: t.order,t.hits⟩ [i] := by
  have absent : i ∉ t.order := by
    intro hi
    rcases h.new i hi with old|⟨j,hj,le⟩
    · exact fresh old
    have := later _ hj
    omega
  refine ⟨⟨List.nodup_cons.mpr ⟨absent,h.good.once⟩,?_,
    fun k hk => List.mem_cons_of_mem _ (h.good.hit _ hk)⟩,
    fun k hk => List.mem_cons_of_mem _ (h.more _ hk),by simp,?_,?_⟩
  · intro k hk j hj
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp hk with rfl|old
    · exact h.used j hj
    exact h.good.down _ old j hj
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|old
    · exact Or.inr ⟨_,by simp,Nat.le_refl _⟩
    rcases h.new _ old with a|⟨j,hj,le⟩
    · exact Or.inl a
    exact Or.inr ⟨i,by simp,Nat.le_trans (Nat.le_of_lt (later j hj)) le⟩
  intro k
  have eq := h.count k
  simp only [calls,children,List.count_cons,List.count_nil,List.flatMap_cons,List.count_append] at *
  omega

-- Project source indices to class names. A class's outgoing labels are
-- independent of the occurrence used to reach it.
structure Plan (cs ds : List Record) (rs : List Nat) (f : Nat → Nat) : Prop where
  valid : Depth.Valid cs
  roots : starts cs rs
  link : ∀ i, Reach cs rs i → edges ds (f i) = (edges cs i).map f
  later : ∀ i, Reach cs rs i → ∀ j ∈ edges ds (f i), f i < j

def Sim (cs ds : List Record) (f : Nat → Nat) (n : Nat) (xs : List Nat) :=
  ∀ (s : Memo) (a : State), Closed ds s → s.order = project f a.order →
    let t := xs.foldl (walk cs f n) s
    let b := xs.foldl (Import.dfs cs n) a
    Change ds s t (xs.map f) ∧ t.order = project f b.order ∧
      ((∀ i ∈ xs, f i ∈ s.order) → t.order = s.order)

variable {n : Nat}

theorem batch (each : ∀ i ∈ xs, Sim cs ds f n [i]) : Sim cs ds f n xs := by
  induction xs with
  | nil =>
    intro s a g eq
    exact ⟨nothing g,eq,fun _ => rfl⟩
  | cons i xs ih =>
    intro s a g eq
    obtain ⟨h,e,k⟩ := each i (by simp) s a g eq
    obtain ⟨t,p,r⟩ := ih (fun j hj => each j (by simp [hj])) _ _ h.good e
    refine ⟨join h t,p,fun seen => ?_⟩
    exact (r (fun j hj => h.more _ (seen j (by simp [hj])))).trans (k
      (fun j hj => seen j (by simp at hj; simp [hj])))

theorem sync (h : Plan cs ds rs f) (live : Reach cs rs i) (n : Nat)
    (bound : cs.length ≤ i + n) : Sim cs ds f n [i] := by
  have hi := reachBound h.valid h.roots live
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro s a g eq
    have child : Sim cs ds f n (edges cs i) := by
      apply batch
      intro j hj
      have b := Visit.forward h.valid hi hj
      exact ih (.edge live (Visit.listed hi) hj) (by omega) b.2
    obtain ⟨step,same,noop⟩ := child s a g eq
    let t := (edges cs i).foldl (walk cs f n) s
    let b := (edges cs i).foldl (Import.dfs cs n) a
    have contains : ∀ j ∈ a.order, f j ∈ s.order := fun j hj => by
      rw [eq,memProject]
      exact List.mem_map_of_mem hj
    simp only [List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,walk,Import.dfs]
    by_cases hit : f i ∈ s.order
    · rw [ite_eq_left hit]
      refine ⟨early g hit,?_,fun _ => rfl⟩
      by_cases old : i ∈ a.order
      · rw [ite_eq_left old]; exact eq
      rw [ite_eq_right old]
      have frozen := noop (fun j hj => g.down _ hit _ (by
        rw [h.link i live]; exact List.mem_map_of_mem hj))
      change s.order = project f (allocate {b with done := i :: b.done} i).order
      have back : project f b.order = s.order := same.symm.trans frozen
      unfold allocate
      split
      · exact back.symm
      change s.order = add (f i) (project f b.order)
      rw [back,add,ite_eq_left hit]
    have fresh : i ∉ a.order := fun old => hit (contains i old)
    rw [ite_eq_right hit,ite_eq_right fresh]
    rw [← h.link i live] at step
    have growth := insert g hit (h.later i live) step
    refine ⟨growth,?_,fun seen => False.elim (hit (seen i (by simp)))⟩
    change f i :: t.order = project f (allocate {b with done := i :: b.done} i).order
    have new : f i ∉ t.order := (List.nodup_cons.mp growth.good.once).1
    have skip : i ∉ b.order := fun mem => new (same.symm ▸ memProject.mpr (List.mem_map_of_mem mem))
    unfold allocate
    rw [ite_eq_right skip]
    change f i :: t.order = add (f i) (project f b.order)
    rw [←same,add,ite_eq_right new]

theorem simulated (h : Plan cs ds rs f) :
    Change ds empty (run cs rs f) (rs.map f) ∧
      (run cs rs f).order = project f (Import.walk cs rs).order := by
  have all : Sim cs ds f cs.length rs := batch (fun i hi => sync h (.root hi) _ (by omega))
  have g : Closed ds empty := by constructor <;> simp [empty]
  have out := all empty Visit.empty g rfl
  exact ⟨out.1,out.2.1⟩

theorem mapped (h : Valid cs ds rs ss tab) (live : Reach cs rs i) :
    edges ds (slot tab i) = (edges cs i).map (slot tab) := by
  obtain ⟨c,a,b,_⟩ := assigned h (Reindex.retained h live)
  simp [edges,cell,a,b,move]

def code (cs : List Record) (rs : List Nat) :=
  slot (Import.table (Import.post cs rs).2) ∘ slot (Import.walk cs rs).order.zipIdx

theorem plan (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) : Plan cs (Import.load cs rs).2 rs (code cs rs) := by
  have a := Import.postValid v p r ne
  have b := Import.loaded a
  refine ⟨v,r,?_,?_⟩
  · intro i hi
    have eq := mapped b (Reindex.mapped a hi)
    rw [mapped a hi,List.map_map] at eq
    exact eq
  intro i hi j hj
  have bound := reachBound b.dst (Graph.rootedIff.mp (Graph.targetRoots b)).2 (Reindex.mapped b (Reindex.mapped a hi))
  exact (Visit.forward b.dst bound hj).1

theorem record (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (live : Reach cs rs i) :
    (Import.load cs rs).2[code cs rs i]? =
      some (Import.changeRefs (code cs rs) (Visit.cell cs i)) := by
  have a := Import.postValid v p r ne
  have b := Import.loaded a
  obtain ⟨x,xi,y,_⟩ := assigned a (Reindex.retained a live)
  obtain ⟨z,zi,w,_⟩ := assigned b (Reindex.retained b (Reindex.mapped a live))
  rw [y] at zi
  obtain rfl := Option.some.inj zi
  simpa [Import.load,Import.merge,code,Import.changeRefs,move,Visit.cell,xi,List.map_map] using w

theorem rangeMap (xs : List Nat) (nd : xs.Nodup) :
    xs.map (slot xs.zipIdx) = List.range xs.length := by
  apply List.ext_getElem (by simp)
  intro i h _
  have e : i < xs.length := by simpa using h
  simp [Visit.position (List.getElem_mem e),nd.idxOf_getElem]

theorem firstPass (v : Depth.Valid cs) (r : starts cs rs) :
    project (code cs rs) (Import.walk cs rs).order =
    project (slot (Import.table (Import.post cs rs).2)) (List.range (Import.post cs rs).2.length) := by
  unfold project code
  rw [←List.map_map,rangeMap _ (Import.roots v r).1.once]
  simp [Import.post,Visit.rewrite]

theorem slotEq (v : Depth.Valid cs) (bi : i < cs.length) (bj : j < cs.length) :
    slot (Import.table cs) i = slot (Import.table cs) j ↔ Import.keys cs i = Import.keys cs j :=
  (Import.mergedExactly v bi bj).trans (Import.exactKey v bi bj).symm

theorem survivor (v : Depth.Valid cs) (xs : List Nat)
    (asc : xs.Pairwise (· < ·)) (bound : ∀ i ∈ xs, i < cs.length)
    (incl : ∀ i ∈ xs, Import.keys cs i ∈ xs) :
    project (slot (Import.table cs)) xs =
      (xs.filter (fun i => Import.keys cs i == i)).map (slot (Import.table cs)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    let f := slot (Import.table cs)
    obtain ⟨order,rest⟩ := List.pairwise_cons.mp asc
    have b := bound i (by simp)
    have bs := fun j (hj : j ∈ xs) => bound j (by simp [hj])
    have sub : ∀ j ∈ xs, Import.keys cs j ∈ xs := by
      intro j hj
      have h := (Import.representative v (bs j hj)).1
      have := order j hj
      exact (List.mem_cons.mp (incl j (by simp [hj]))).resolve_left (by omega)
    have eq := ih rest bs sub
    have addEq : project f (i::xs) = add (f i) (project f xs) := rfl
    rw [addEq,List.filter_cons]
    by_cases same : Import.keys cs i = i
    · have absent : f i ∉ project f xs := by
        intro present
        obtain ⟨j,hj,e⟩ := List.mem_map.mp (memProject.mp present)
        have bad := (slotEq v (bs j hj) b).mp e
        have := order j hj
        have := (Import.representative v (bs j hj)).1
        omega
      simp only [same,beq_self_eq_true,ite_true,List.map_cons,add,ite_eq_right absent]
      rw [eq]
    have hit : f i ∈ project f xs := by
      have a := Import.representative v b
      exact memProject.mpr (List.mem_map.mpr ⟨_,(List.mem_cons.mp (incl i (by simp))).resolve_left same,
        (slotEq v a.2.1 b).mpr a.2.2.1⟩)
    rw [add,ite_eq_left hit,eq]
    simp [same]

theorem slots (_v : Depth.Valid cs) : (Import.kept cs).map (slot (Import.table cs)) =
    List.range (Import.compact cs).length := by
  have nd : (Import.kept cs).Nodup :=
    List.Pairwise.imp (fun h => Nat.ne_of_lt h) (Import.ascending cs)
  rw [Import.compact,List.length_map,←rangeMap _ nd]
  apply List.map_congr_left
  intro i hi
  obtain ⟨b,e⟩ := Import.retainedIff.mp hi
  rw [(Import.entry b).2,Import.index,e,Visit.position hi]

theorem secondPass (v : Depth.Valid cs) :
    project (slot (Import.table cs)) (List.range cs.length) = List.range (Import.compact cs).length :=
  (survivor v _ List.pairwise_lt_range (fun _ hi => List.mem_range.mp hi)
    (fun _ hi => List.mem_range.mpr (Import.representative v (List.mem_range.mp hi)).2.1)).trans
    (slots v)

theorem sameOrder (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) :
    (run cs rs (code cs rs)).order = List.range (Import.load cs rs).2.length :=
  (simulated (plan v p r ne)).2.trans
    ((firstPass v r).trans (secondPass (Import.postValid v p r ne).dst))

theorem rootSlots (cs : List Record) (rs : List Nat) :
    rs.map (code cs rs) = (Import.load cs rs).1 := by
  simp [code,Import.load,Import.merge,Import.post]

theorem allEdges (ds : List Record) :
    (List.range ds.length).flatMap (edges ds) = ds.flatMap Record.refs := by
  have e : (List.range ds.length).map (cell ds) = ds := by
    apply List.ext_getElem (by simp)
    intro i _ b
    simp [cell,b]
  calc
    _ = ((List.range ds.length).map (cell ds)).flatMap Record.refs := by
      rw [List.flatMap_map];rfl
    _ = _ := by rw [e]

def uses (rs : List Nat) (cs : List Record) := rs ++ cs.flatMap Record.refs

theorem occurrences (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (i : Nat) :
    let q := Import.load cs rs
    calls (run cs rs (code cs rs)) i = (uses q.1 q.2).count i := by
  have eq := (simulated (plan v p r ne)).1.count i
  simp only [children,rootSlots,sameOrder v p r ne,allEdges] at eq
  simpa [uses,Nat.add_comm,empty,calls] using eq

theorem one (hi : i < n) : (List.range n).count i = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.count_append]
    by_cases e : i = n
    · subst i
      simp [List.count_eq_zero_of_not_mem (show n ∉ List.range n by simp)]
    simp [ih (by omega),Ne.symm e]

theorem hitIff (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (i : Nat) :
    let q := Import.load cs rs
    i ∈ (run cs rs (code cs rs)).hits ↔ (uses q.1 q.2).count i > 1 := by
  dsimp only
  rw [←occurrences v p r ne i,calls,sameOrder v p r ne]
  by_cases b : i < (Import.load cs rs).2.length
  · rw [one b,← List.count_pos_iff]
    omega
  have absent : i ∉ (run cs rs (code cs rs)).hits := by
    intro h
    have mem := (simulated (plan v p r ne)).1.good.hit i h
    rw [sameOrder v p r ne,List.mem_range] at mem
    contradiction
  rw [List.count_eq_zero_of_not_mem absent,
    List.count_eq_zero_of_not_mem (show i ∉ List.range (Import.load cs rs).2.length by simpa using b)]
  simp [absent]

-- Reranking may move a row, but all occurrences follow its slot.
theorem permutation (h : Valid cs ds rs ss tab) (zero : Nat → Bool) :
    (Visit.run ds ss zero).order.Perm (List.range ds.length) := by
  have start := (Graph.rootedIff.mp (Graph.targetRoots h)).2
  apply (List.perm_ext_iff_of_nodup (Visit.rootPass h.dst start zero).1.once List.nodup_range).mpr
  intro i
  rw [Visit.exactDomain h.dst start,List.mem_range]
  exact ⟨reachBound h.dst start,noDead h⟩

theorem slotUnique (hi : i ∈ xs) (hj : j ∈ xs) :
    slot xs.zipIdx i = slot xs.zipIdx j ↔ i = j := by
  rw [Visit.position hi,Visit.position hj]
  refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
  have h := congrArg (fun k => xs[k]?) eq
  have x := List.idxOf_lt_length_of_mem hi
  have y := List.idxOf_lt_length_of_mem hj
  simpa [List.getElem?_eq_getElem x,List.getElem?_eq_getElem y,List.getElem_idxOf] using h

theorem countMap (hi : i ∈ xs) (sub : ∀ j ∈ ys, j ∈ xs) :
    (ys.map (slot xs.zipIdx)).count (slot xs.zipIdx i) = ys.count i := by
  induction ys with
  | nil => rfl
  | cons j ys ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq,slotUnique (sub j (by simp)) hi,
      ih (fun k hk => sub k (by simp [hk]))]

theorem occurrenceBound (v : Depth.Valid cs) (r : starts cs rs) (hi : i ∈ uses rs cs) :
    i < cs.length := by
  rcases List.mem_append.mp hi with root|edge
  · exact r i root
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp edge
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp hc
  exact (v _ (Depth.listed e) i h).2

theorem reranked (h : Valid cs ds rs ss tab) (zero : Nat → Bool) (hi : i < ds.length) :
    let xs := (Visit.run ds ss zero).order
    let q := Visit.reorder ds ss zero
    (uses q.1 q.2).count (slot xs.zipIdx i) = (uses ss ds).count i := by
  let xs := (Visit.run ds ss zero).order
  have perm := permutation h zero
  have mem : ∀ j, j ∈ xs ↔ j < ds.length := fun _ => perm.mem_iff.trans List.mem_range
  have start := (Graph.rootedIff.mp (Graph.targetRoots h)).2
  have eq := countMap (ys := uses ss ds) ((mem i).mpr hi)
    (fun j hj => (mem j).mpr (occurrenceBound h.dst start hj))
  have same := (perm.flatMap_right (edges ds)).map (slot xs.zipIdx)
  rw [allEdges,List.map_flatMap] at same
  dsimp only [uses,Visit.reorder,Visit.rewrite]
  unfold uses at eq
  rw [List.map_append,List.count_append] at eq
  rw [List.count_append,List.flatMap_map]
  exact (congrArg (_ + ·) (same.count_eq (slot xs.zipIdx i))).trans eq

theorem entryAt (xs : List Nat) (cs : List Record) (w i base j : Nat)
    (bound : j < cs.length) :
    ∃ value, (Cache.entries w xs i base cs)[j]? = some value ∧
      (value % 2 = 1 ↔ xs.count (i+j) > 1) := by
  induction cs generalizing i base j with
  | nil => contradiction
  | cons c cs ih =>
    cases j with
    | zero =>
      rw [Cache.entries,List.getElem?_cons_zero]
      exact ⟨_,rfl,(Cache.entryFields _ _).2⟩
    | succ j =>
      rw [Cache.entries,List.getElem?_cons_succ,show i + j.succ = i+1+j by omega]
      exact ih _ _ j (by simpa using bound)

theorem finalBit (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (w : Nat) (hi : i < (Import.load cs rs).2.length) :
    let q := Import.load cs rs
    let zero := Weight.labels q.2
    let xs := (Visit.run q.2 q.1 zero).order
    let out := Visit.reorder q.2 q.1 zero
    ∃ value, (Cache.table w out.1 out.2)[slot xs.zipIdx i]? = some value ∧
      (value % 2 = 1 ↔ i ∈ (run cs rs (code cs rs)).hits) := by
  let q := Import.load cs rs
  let zero := Weight.labels q.2
  let xs := (Visit.run q.2 q.1 zero).order
  let out := Visit.reorder q.2 q.1 zero
  have h := Import.loaded (Import.postValid v p r ne)
  have mem : i ∈ xs := (permutation h zero).mem_iff.mpr (List.mem_range.mpr hi)
  have bound : slot xs.zipIdx i < out.2.length := by
    rw [Visit.position mem]
    simpa [out,Visit.reorder,Visit.rewrite,xs] using List.idxOf_lt_length_of_mem mem
  obtain ⟨value,atRow,bit⟩ := entryAt (uses out.1 out.2) out.2 w 0 0 _ bound
  have counts : (uses out.1 out.2).count (slot xs.zipIdx i) = (uses q.1 q.2).count i :=
    reranked h zero hi
  rw [Nat.zero_add,counts] at bit
  exact ⟨_,atRow,bit.trans (hitIff v p r ne i).symm⟩

-- Renaming the class identifiers has no effect on the algorithm.
def rename (token : Nat → Nat) (s : Memo) :=
  Memo.mk (s.order.map token) (s.hits.map token)

variable {token : Nat → Nat}

theorem nameMem (inj : Function.Injective token) :
    token i ∈ xs.map token ↔ i ∈ xs := by
  constructor
  · intro mem
    obtain ⟨j,h,e⟩ := List.mem_map.mp mem
    exact inj e ▸ h
  exact List.mem_map_of_mem

theorem stepNames (inj : Function.Injective token) (n : Nat) (cs : List Record)
    (f : Nat → Nat) (s : Memo) (i : Nat) :
    walk cs (token ∘ f) n (rename token s) i = rename token (walk cs f n s i) := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    have all : ∀ xs : List Nat, ∀ a : Memo,
        xs.foldl (walk cs (token ∘ f) n) (rename token a) =
        rename token (xs.foldl (walk cs f n) a) := by
      intro xs
      induction xs with
      | nil => intro _;rfl
      | cons j xs ind => intro a;rw [List.foldl_cons,List.foldl_cons,ih,ind]
    rw [walk,walk]
    have mem : (token ∘ f) i ∈ (rename token s).order ↔ f i ∈ s.order := nameMem inj
    simp only [mem]
    split
    · rfl
    rw [all]
    rfl

theorem renamed (inj : Function.Injective token) (cs : List Record) (rs : List Nat)
    (f : Nat → Nat) :
    run cs rs (token ∘ f) = rename token (run cs rs f) := by
  have aux : ∀ xs : List Nat, ∀ a : Memo,
      xs.foldl (walk cs (token ∘ f) cs.length) (rename token a) =
      rename token (xs.foldl (walk cs f cs.length) a) := by
    intro xs
    induction xs with
    | nil => intro _;rfl
    | cons j xs ih => intro a;rw [List.foldl_cons,List.foldl_cons,stepNames inj,ih]
  exact aux rs empty

theorem names (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (inj : Function.Injective token) :
    (run cs rs (token ∘ code cs rs)).order = (List.range (Import.load cs rs).2.length).map token := by
  rw [renamed inj,rename,sameOrder v p r ne]

theorem flags (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (w : Nat) (inj : Function.Injective token)
    (hi : i < (Import.load cs rs).2.length) :
    let q := Import.load cs rs
    let zero := Weight.labels q.2
    let xs := (Visit.run q.2 q.1 zero).order
    let out := Visit.reorder q.2 q.1 zero
    ∃ value, (Cache.table w out.1 out.2)[slot xs.zipIdx i]? = some value ∧
      (value % 2 = 1 ↔ token i ∈ (run cs rs (token ∘ code cs rs)).hits) := by
  rw [renamed inj]
  simpa only [rename,nameMem inj] using finalBit v p r ne w hi
end Cells.Early

#print axioms Cells.Early.addMem
#print axioms Cells.Early.memProject
#print axioms Cells.Early.nothing
#print axioms Cells.Early.join
#print axioms Cells.Early.early
#print axioms Cells.Early.insert
#print axioms Cells.Early.batch
#print axioms Cells.Early.sync
#print axioms Cells.Early.simulated
#print axioms Cells.Early.mapped
#print axioms Cells.Early.plan
#print axioms Cells.Early.record
#print axioms Cells.Early.rangeMap
#print axioms Cells.Early.firstPass
#print axioms Cells.Early.slotEq
#print axioms Cells.Early.survivor
#print axioms Cells.Early.slots
#print axioms Cells.Early.secondPass
#print axioms Cells.Early.sameOrder
#print axioms Cells.Early.rootSlots
#print axioms Cells.Early.allEdges
#print axioms Cells.Early.occurrences
#print axioms Cells.Early.one
#print axioms Cells.Early.hitIff
#print axioms Cells.Early.permutation
#print axioms Cells.Early.slotUnique
#print axioms Cells.Early.countMap
#print axioms Cells.Early.occurrenceBound
#print axioms Cells.Early.reranked
#print axioms Cells.Early.entryAt
#print axioms Cells.Early.finalBit
#print axioms Cells.Early.nameMem
#print axioms Cells.Early.stepNames
#print axioms Cells.Early.renamed
#print axioms Cells.Early.names
#print axioms Cells.Early.flags


namespace Cells.Fixed
open Visit Reindex
variable {cs ds es : List Record} {rs ss xs : List Nat} {i j : Nat}
  {t : Table} {f g : Nat → Nat}

-- Two descriptions of the same reachable rows, with no repeated rows
-- in either description, must induce the same identity classes.
structure Image (cs : List Record) (rs : List Nat) (ds : List Record) (f : Nat → Nat) : Prop where
  unique : ds.Nodup
  table : ∀ i, Reach cs rs i → ds[f i]? = some (Import.row cs f i)

theorem child (v : Depth.Valid cs) (r : starts cs rs) (a : Reach cs rs i)
    (e : j ∈ edges cs i) : Reach cs rs j :=
  Reach.edge a (Visit.listed (reachBound v r a)) e

theorem exactRow (h : Image cs rs ds f) (a : Reach cs rs i) (b : Reach cs rs j) :
    f i = f j ↔ Import.row cs f i = Import.row cs f j := by
  have l := h.table i a
  have m := h.table j b
  constructor
  · intro eq
    rw [eq,m] at l
    exact (Option.some.inj l).symm
  intro eq
  obtain ⟨li,le⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨mi,me⟩ := List.getElem?_eq_some_iff.mp m
  exact (h.unique.idxOf_getElem _ li).symm.trans
    ((congrArg (fun x => ds.idxOf x) (le.trans (eq.trans me.symm))).trans
      (h.unique.idxOf_getElem _ mi))

theorem classes {i j : Nat} (v : Depth.Valid cs) (r : starts cs rs)
    (h : Image cs rs ds f) (k : Image cs rs es g)
    (a : Reach cs rs i) (b : Reach cs rs j) : f i = f j ↔ g i = g j := by
  have same : ∀ x ∈ edges cs i, ∀ y ∈ edges cs j, f x = f y ↔ g x = g y := by
    intro x hx y hy
    have lt := (Visit.forward v (reachBound v r a) hx).1
    have bound := reachBound v r (child v r a hx)
    exact classes v r h k (child v r a hx) (child v r b hy)
  rw [exactRow h a b, exactRow k a b]
  have eq := Import.childrenEq same
  unfold edges at eq
  simp only [Import.row,Import.changeRefs,Record.mk.injEq,eq]
termination_by cs.length - i
decreasing_by omega

theorem normal (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs) (ne : rs ≠ []) :
    Image cs rs (Import.load cs rs).2 (Early.code cs rs) :=
  ⟨Import.noDuplicates v p r ne, fun _ a => Early.record v p r ne a⟩

theorem lift (h : Valid cs ds rs ss t) (k : Image ds ss es g) :
    Image cs rs es (g ∘ slot t) := by
  refine ⟨k.unique,?_⟩
  intro i a
  obtain ⟨c,e,q,_⟩ := assigned h (retained h a)
  simpa [Import.row, cell,e,q,move,Import.changeRefs,List.map_map] using
    k.table _ (mapped h a)

theorem schedule (v : Depth.Valid cs) (r : starts cs rs)
    (w : Depth.Valid ds) (h : Image cs rs ds f) : Early.Plan cs ds rs f := by
  refine ⟨v,r,?_,?_⟩
  · intro i a
    simp [edges,cell,h.table i a,Import.row,Import.changeRefs]
  intro i a j e
  exact (Visit.forward w (List.getElem?_eq_some_iff.mp (h.table i a)).choose e).1

-- Descent commutes with a reindexing, even when the two physical row
-- counts give different recursion budgets.
theorem step {i : Nat} (h : Valid cs ds rs ss t) (g : Nat → Nat) (a : Reach cs rs i)
    (n m : Nat) (x : cs.length ≤ i+n) (y : ds.length ≤ slot t i+m) (s : Early.Memo) :
    Early.walk cs (g ∘ slot t) n s i = Early.walk ds g m s (slot t i) := by
  have r := (Graph.rootedIff.mp (Graph.sourceRoots h)).2
  have bi := reachBound h.src r a
  have bj := reachBound h.dst (Graph.rootedIff.mp (Graph.targetRoots h)).2 (mapped h a)
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      have all : ∀ xs : List Nat, (∀ j ∈ xs, j ∈ edges cs i) → ∀ s : Early.Memo,
          xs.foldl (Early.walk cs (g ∘ slot t) n) s =
          (xs.map (slot t)).foldl (Early.walk ds g m) s := by
        intro xs
        induction xs with
        | nil => intros; rfl
        | cons j xs ih =>
          intro sub u
          have e := sub j (by simp)
          have lt := (Visit.forward h.src bi e).1
          have e' : slot t j ∈ edges ds (slot t i) := by
            rw [Early.mapped h a]
            exact List.mem_map_of_mem e
          have gt := (Visit.forward h.dst bj e').1
          rw [List.foldl_cons,List.map_cons,List.foldl_cons,
            step h g (child h.src r a e) n m (by omega) (by omega),
            ih (fun k hk => sub k (by simp [hk]))]
      simp only [Early.walk,Function.comp_apply,Early.mapped h a, all _ (fun _ e => e)]
termination_by n

theorem transport (h : Valid cs ds rs ss t) (g : Nat → Nat) :
    Early.run cs rs (g ∘ slot t) = Early.run ds ss g := by
  have all : ∀ xs : List Nat, (∀ i ∈ xs, i ∈ rs) → ∀ s : Early.Memo,
      xs.foldl (Early.walk cs (g ∘ slot t) cs.length) s =
      (xs.map (slot t)).foldl (Early.walk ds g ds.length) s := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons i xs ih =>
      intro sub s
      rw [List.foldl_cons,List.map_cons,List.foldl_cons,
        step h g (Reach.root (sub i (by simp))) _ ds.length (by omega) (by omega),
        ih (fun k hk => sub k (by simp [hk]))]
  unfold Early.run
  rw [←h.roots]
  exact all rs (fun _ a => a) _

-- Keep the physical row responsible for the first allocation of each
-- class. The traversal list is already in reverse completion order.
def picks (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | i :: is =>
    let tail := picks f is
    if f i ∈ is.map f then tail else i :: tail

theorem subset (a : i ∈ picks f xs) : i ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    simp only [picks] at a
    split at a
    · exact List.mem_cons_of_mem j (ih a)
    rcases List.mem_cons.mp a with e|e
    · simp [e]
    exact List.mem_cons_of_mem j (ih e)

theorem project (f : Nat → Nat) (xs : List Nat) :
    (picks f xs).map f = Early.project f xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have mem : f i ∈ Early.project f xs ↔ f i ∈ xs.map f := Early.memProject
    change _ = Early.add (f i) (Early.project f xs)
    simp only [picks,Early.add,mem]
    split <;> simp [ih]

theorem shared (same : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j ↔ g i = g j) :
    picks f xs = picks g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have mem : f i ∈ xs.map f ↔ g i ∈ xs.map g := by
      simp only [List.mem_map]
      exact exists_congr fun j => and_congr_right fun hj =>
        same j (by simp [hj]) i (by simp)
    have eq := ih (fun a ha b hb => same a (by simp [ha]) b (by simp [hb]))
    simp only [picks,mem,eq]

theorem indexed (h : xs.map f = List.range n) (a : i ∈ xs) :
    f i = xs.idxOf i := by
  have hk := List.idxOf_lt_length_of_mem a
  have eq := congrArg (fun ys => ys[xs.idxOf i]?) h
  have len := congrArg List.length h
  simp only [List.length_range,List.length_map] at len
  simpa [hk,show xs.idxOf i < n by omega,List.getElem_idxOf] using eq

theorem covers (h : (picks f xs).map f = List.range n) (a : i < n) :
    ∃ j ∈ picks f xs, f j = i := by
  have mem := List.mem_range.mpr a
  rw [←h] at mem
  exact List.mem_map.mp mem

def keep (cs : List Record) (rs : List Nat) :=
  picks (Early.code cs rs) (Import.walk cs rs).order

theorem numbers (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs) (ne : rs ≠ []) :
    (keep cs rs).map (Early.code cs rs) = List.range (Import.load cs rs).2.length := by
  rw [keep,project,←(Early.simulated (Early.plan v p r ne)).2,Early.sameOrder v p r ne]

theorem common (h : Valid cs ds rs ss t) :
    (keep cs rs).map (Early.code ds ss ∘ slot t) =
    List.range (Import.load ds ss).2.length := by
  have a := Graph.rootedIff.mp (Graph.sourceRoots h)
  have b := Graph.rootedIff.mp (Graph.targetRoots h)
  have left := normal h.src h.srcPlain a.2 a.1
  have right := lift h (normal h.dst h.dstPlain b.2 b.1)
  have v := (Import.loaded (Import.postValid h.dst h.dstPlain b.2 b.1)).dst
  have plan := schedule h.src a.2 v right
  have same := shared (xs := (Import.walk cs rs).order) (fun _ hi _ hj =>
    classes h.src a.2 left right ((Import.domain h.src a.2).mp hi) ((Import.domain h.src a.2).mp hj))
  rw [keep,same,project,←(Early.simulated plan).2,transport h,Early.sameOrder h.dst h.dstPlain b.2 b.1]

theorem agreement (h : Valid cs ds rs ss t) (a : Reach cs rs i) :
    Early.code cs rs i = Early.code ds ss (slot t i) := by
  have l := Graph.rootedIff.mp (Graph.sourceRoots h)
  have r := Graph.rootedIff.mp (Graph.targetRoots h)
  have left := normal h.src h.srcPlain l.2 l.1
  have right := lift h (normal h.dst h.dstPlain r.2 r.1)
  have num := numbers h.src h.srcPlain l.2 l.1
  have bound := (List.getElem?_eq_some_iff.mp (left.table _ a)).choose
  obtain ⟨j,hj,e⟩ := covers num bound
  have live := (Import.domain h.src l.2).mp (subset hj)
  have eq := (classes h.src l.2 left right live a).mp e
  exact e.symm.trans (((indexed num hj).trans (indexed (common h) hj).symm).trans eq)

theorem lengths (h : Valid cs ds rs ss t) :
    (Import.load cs rs).2.length = (Import.load ds ss).2.length := by
  have l := Graph.rootedIff.mp (Graph.sourceRoots h)
  have a := congrArg List.length (numbers h.src h.srcPlain l.2 l.1)
  have b := congrArg List.length (common h)
  simp only [List.length_map,List.length_range] at a b
  exact a.symm.trans b

theorem roots (h : Valid cs ds rs ss t) :
    (Import.load cs rs).1 = (Import.load ds ss).1 := by
  rw [←Early.rootSlots,←Early.rootSlots ds ss]
  calc
    _ = rs.map (Early.code ds ss ∘ slot t) :=
      List.map_congr_left fun _ a => agreement h (.root a)
    _ = _ := by rw [←List.map_map,h.roots]

theorem storage (h : Valid cs ds rs ss t) (a : Reach cs rs i) :
    (Import.load cs rs).2[Early.code cs rs i]? =
    (Import.load ds ss).2[Early.code cs rs i]? := by
  have l := Graph.rootedIff.mp (Graph.sourceRoots h)
  have r := Graph.rootedIff.mp (Graph.targetRoots h)
  have left := normal h.src h.srcPlain l.2 l.1
  have right := lift h (normal h.dst h.dstPlain r.2 r.1)
  have eq := right.table i a
  rw [Function.comp_apply,←agreement h a] at eq
  rw [left.table i a,eq]
  have children : (edges cs i).map (Early.code cs rs) =
      (edges cs i).map (Early.code ds ss ∘ slot t) :=
    List.map_congr_left fun _ e => agreement h (child h.src l.2 a e)
  unfold edges at children
  simp [Import.row,Import.changeRefs,children]

theorem rows (h : Valid cs ds rs ss t) : (Import.load cs rs).2 = (Import.load ds ss).2 := by
  apply List.ext_getElem (lengths h)
  intro i hi hj
  have l := Graph.rootedIff.mp (Graph.sourceRoots h)
  obtain ⟨j,b,rfl⟩ := covers (numbers h.src h.srcPlain l.2 l.1) hi
  have eq := storage h ((Import.domain h.src l.2).mp (subset b))
  simpa [hi,hj] using eq

theorem invariant (h : Valid cs ds rs ss t) : Import.load cs rs = Import.load ds ss :=
  Prod.ext (roots h) (rows h)

theorem identical (h : Valid cs ds rs ss t) (k : Frames.Kind) (crc : Bool) :
    Import.encode cs rs k crc = Import.encode ds ss k crc := by
  simp only [Import.encode,invariant h]

def canonical (cs : List Record) (rs : List Nat) :=
  let q := Import.load cs rs
  Visit.reorder q.2 q.1 (Weight.labels q.2)

theorem sameTable (h : Valid cs ds rs ss t) : canonical cs rs = canonical ds ss := by
  simp only [canonical,invariant h]

theorem compacted (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) :
    let q := Import.load cs rs
    Import.load q.2 q.1 = q := by
  have h := Import.postValid v p r ne
  exact ((invariant h).trans (invariant (Import.loaded h))).symm

theorem fixedImport (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (zero : Nat → Bool) :
    let q := Import.load cs rs
    let pair := Visit.reorder q.2 q.1 zero
    Import.load pair.2 pair.1 = q := by
  have h := Import.loaded (Import.postValid v p r ne)
  have root := Graph.rootedIff.mp (Graph.targetRoots h)
  have perm := Visit.certificate h.dst h.dstPlain root.2 root.1 zero
  exact (invariant perm).symm.trans (compacted v p r ne)

theorem fixedTable (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) :
    let pair := canonical cs rs
    canonical pair.2 pair.1 = pair := by
  have e := fixedImport v p r ne (Weight.labels (Import.load cs rs).2)
  dsimp only at e
  simp only [canonical,e]

theorem fixedBytes (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) :
    let pair := canonical cs rs
    Import.encode pair.2 pair.1 k crc = Import.encode cs rs k crc := by
  have e := fixedImport v p r ne (Weight.labels (Import.load cs rs).2)
  dsimp only at e
  simp only [canonical,Import.encode,e]

def widths (k : Frames.Kind) (cs : List Record) (rs : List Nat) :=
  let pair := canonical cs rs
  Width.selected k pair.1 pair.2

def transcode (k : Frames.Kind) (crc : Bool) (w z : Nat) (src : List Nat)
    (out : Frames.Kind) (check : Bool) : Option (List Nat) :=
  (Frames.read k crc w z src).map (fun pair => Import.encode pair.2 pair.1 out check)

theorem readBack (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (fit : Frames.fits k w z rs cs) :
    let a := widths k cs rs
    Frames.read k crc a.1 a.2 (Import.encode cs rs k crc) = some (canonical cs rs) :=
  (Import.output v p r ne k crc w z fit).2.1

theorem rewriteMode (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (fit : Frames.fits k w z rs cs) (out : Frames.Kind) (check : Bool) :
    let a := widths k cs rs
    transcode k crc a.1 a.2 (Import.encode cs rs k crc) out check =
      some (Import.encode cs rs out check) := by
  have e := readBack v p r ne k crc w z fit
  have same := fixedBytes v p r ne out check
  dsimp only at e same
  simp only [transcode,e,Option.map_some,same]

theorem idempotent (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (fit : Frames.fits k w z rs cs) :
    let a := widths k cs rs
    let dst := Import.encode cs rs k crc
    transcode k crc a.1 a.2 dst k crc = some dst :=
  rewriteMode v p r ne k crc w z fit k crc

theorem source (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) (w z : Nat)
    (fit : Frames.fits k w z rs cs) :
    let a := widths k cs rs
    let src := Frames.write k crc w z rs cs
    let pass := transcode k crc w z src k crc
    pass.bind (fun dst => transcode k crc a.1 a.2 dst k crc) = pass := by
  have eq := idempotent v p r ne k crc w z fit
  dsimp only at eq
  simp only [transcode,Frames.reads fit crc,Option.map_some,Option.bind_some]
  exact eq

theorem cycle (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k out : Frames.Kind) (crc check : Bool) (w z u b : Nat)
    (fit : Frames.fits k w z rs cs) (other : Frames.fits out u b rs cs) :
    let a := widths k cs rs
    let c := widths out cs rs
    let dst := Import.encode cs rs k crc
    (transcode k crc a.1 a.2 dst out check).bind
      (fun mid => transcode out check c.1 c.2 mid k crc) = some dst := by
  have f := rewriteMode v p r ne k crc w z fit out check
  have g := rewriteMode v p r ne out check u b other k crc
  dsimp only at f g
  simp only [f,Option.bind_some,g]

theorem checked {src dst : List Nat} (ok : Reindex.accepts src dst = true)
    (k : Frames.Kind) (crc : Bool) :
    ∃ bytes, (Wide.unpack src).map (fun q => Import.encode q.2 q.1 k crc) = some bytes ∧
      (Wide.unpack dst).map (fun q => Import.encode q.2 q.1 k crc) = some bytes := by
  obtain ⟨cs,ds,rs,ss,t,a,b,h⟩ := Reindex.decoded ok
  exact ⟨_,by rw [a,Option.map_some],by simp [b,identical h k crc]⟩

-- Materialize the two memo tables and the final weights once per run.
def fast (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :=
  let (ps,es) := Import.post cs rs
  let (t,ds) := Import.prepare es
  let (_,_,weights) := Weight.stages ds
  Visit.encode ds (ps.map (slot t)) (fun i => weights i == 0) k crc

theorem fastEq (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :
    fast cs rs k crc = Import.encode cs rs k crc := by
  simp only [fast,Import.prepareEq,Weight.stagesEq,Import.encode,Import.load,Import.merge]
  rfl

def replay (k : Frames.Kind) (crc : Bool) (w z : Nat) (src : List Nat)
    (out : Frames.Kind) (check : Bool) :=
  (Frames.read k crc w z src).map (fun q => fast q.2 q.1 out check)

theorem replayEq (k : Frames.Kind) (crc : Bool) (w z : Nat) (src : List Nat)
    (out : Frames.Kind) (check : Bool) :
    replay k crc w z src out check = transcode k crc w z src out check := by
  simp only [replay,transcode,fastEq]

end Cells.Fixed

#print axioms Cells.Fixed.child
#print axioms Cells.Fixed.exactRow
#print axioms Cells.Fixed.classes
#print axioms Cells.Fixed.normal
#print axioms Cells.Fixed.lift
#print axioms Cells.Fixed.schedule
#print axioms Cells.Fixed.step
#print axioms Cells.Fixed.transport
#print axioms Cells.Fixed.subset
#print axioms Cells.Fixed.project
#print axioms Cells.Fixed.shared
#print axioms Cells.Fixed.indexed
#print axioms Cells.Fixed.covers
#print axioms Cells.Fixed.numbers
#print axioms Cells.Fixed.common
#print axioms Cells.Fixed.agreement
#print axioms Cells.Fixed.lengths
#print axioms Cells.Fixed.roots
#print axioms Cells.Fixed.storage
#print axioms Cells.Fixed.rows
#print axioms Cells.Fixed.invariant
#print axioms Cells.Fixed.identical
#print axioms Cells.Fixed.sameTable
#print axioms Cells.Fixed.compacted
#print axioms Cells.Fixed.fixedImport
#print axioms Cells.Fixed.fixedTable
#print axioms Cells.Fixed.fixedBytes
#print axioms Cells.Fixed.readBack
#print axioms Cells.Fixed.rewriteMode
#print axioms Cells.Fixed.idempotent
#print axioms Cells.Fixed.source
#print axioms Cells.Fixed.cycle
#print axioms Cells.Fixed.checked
#print axioms Cells.Fixed.fastEq
#print axioms Cells.Fixed.replayEq


namespace Cells.Forest
open Visit Reindex
variable {cs ds : List Record} {rs ss xs ys : List Nat} {i j : Nat} {t : Table}

-- An exact ordered term. Physical slots and the sharing pattern are erased.
inductive Tree where
  | nil
  | node (special odd : Bool) (payload : List Nat) (children : Tree)
  | pair (left right : Tree)
  deriving DecidableEq

def pack (xs : List Tree) := xs.foldr Tree.pair Tree.nil

def grow (cs : List Record) : Nat → Nat → Tree
  | 0, _ => .nil
  | n+1, i =>
    let c := cell cs i
    .node c.special c.odd c.payload (pack (c.refs.map (grow cs n)))

def term (cs : List Record) := grow cs cs.length
def roots (cs : List Record) (rs : List Nat) := rs.map (term cs)

theorem unpack {a b : List Tree} (eq : pack a = pack b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [pack]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change Tree.pair x (pack xs) = Tree.pair y (pack ys) at eq
      obtain ⟨rfl,e⟩ := Tree.pair.inj eq
      rw [ih e]

theorem stable (v : Depth.Valid cs) (hi : i < cs.length) (n : Nat)
    (ok : cs.length ≤ i+n) : grow cs n i = grow cs (n+1) i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have h : (edges cs i).map (grow cs n) = (edges cs i).map (grow cs (n+1)) := by
      refine List.map_congr_left ?_
      intro j hj
      obtain ⟨lt,b⟩ := Visit.forward v hi hj
      exact ih b (by omega)
    unfold edges at h
    conv => lhs; rw [grow]
    conv => rhs; rw [grow]
    simp only [h]

theorem expand (v : Depth.Valid cs) (hi : i < cs.length) :
    term cs i = Tree.node (cell cs i).special (cell cs i).odd (cell cs i).payload
      (pack ((edges cs i).map (term cs))) := by
  unfold term
  exact stable v hi cs.length (by omega)

theorem parts (v : Depth.Valid cs) (w : Depth.Valid ds)
    (a : i < cs.length) (b : j < ds.length) (eq : term cs i = term ds j) :
    (cell cs i).special = (cell ds j).special ∧ (cell cs i).odd = (cell ds j).odd ∧
    (cell cs i).payload = (cell ds j).payload ∧ roots cs (edges cs i) = roots ds (edges ds j) := by
  rw [expand v a,expand w b,Tree.node.injEq] at eq
  exact ⟨eq.1,eq.2.1,eq.2.2.1,unpack eq.2.2.2⟩

theorem preserve (h : Valid cs ds rs ss t) (n : Nat)
    (a : Reach cs rs i) : grow cs n i = grow ds n (slot t i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have same : (edges cs i).map (grow cs n) = (edges ds (slot t i)).map (grow ds n) := by
      rw [Early.mapped h a,List.map_map]
      exact List.map_congr_left fun j hj =>
        ih (Fixed.child h.src (Graph.rootedIff.mp (Graph.sourceRoots h)).2 a hj)
    obtain ⟨c,hc,e,_⟩ := assigned h (retained h a)
    simp [edges,cell,hc,e,move,List.map_map] at same
    simp [grow,cell,hc,e,move,List.map_map]
    exact congrArg pack (List.map_congr_left same)

theorem enough (v : Depth.Valid cs) (hi : i < cs.length) (n : Nat) :
    grow cs (cs.length+n) i = term cs i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,←stable v hi _ (by omega),ih]

theorem mapped (h : Valid cs ds rs ss t) (a : Reach cs rs i) :
    term cs i = term ds (slot t i) := by
  have b := reachBound h.dst (Graph.rootedIff.mp (Graph.targetRoots h)).2 (Reindex.mapped h a)
  rw [←enough h.src (retained h a).1 ds.length,←enough h.dst b cs.length,
    Nat.add_comm, preserve h _ a]

theorem ordered (h : Valid cs ds rs ss t) : roots cs rs = roots ds ss := by
  rw [roots,roots,←h.roots,List.map_map]
  exact List.map_congr_left fun i hi => mapped h (.root hi)

theorem align {f : Nat → Nat} (same : roots cs xs = roots ds ys)
    (matchRow : ∀ x ∈ xs, ∀ y ∈ ys, term cs x = term ds y → f x = y) :
    xs.map f = ys := by
  induction xs generalizing ys with
  | nil => simpa [roots] using same
  | cons i xs ih =>
    cases ys with
    | nil => simp [roots] at same
    | cons j ys =>
      simp only [roots,List.map_cons,List.cons.injEq] at same
      exact (List.cons.injEq _ _ _ _).mpr (And.intro (matchRow i (by simp) j (by simp) same.1)
        (ih same.2 (fun x hx y hy => matchRow x (by simp [hx]) y (by simp [hy]))))

theorem unique {i j : Nat} (v : Depth.Valid cs) (nd : cs.Nodup)
    (a : i < cs.length) (b : j < cs.length) (eq : term cs i = term cs j) : i = j := by
  obtain ⟨s,o,p,k⟩ := parts v v a b eq
  have children := align (f := id) k (by
    intro x hx y hy e
    obtain ⟨lt,bx⟩ := Visit.forward v a hx
    have by' := (Visit.forward v b hy).2
    exact unique v nd bx by' e)
  simp only [List.map_id,edges] at children
  have row : cell cs i = cell cs j := by
    generalize cell cs i = x at s o p children ⊢; generalize cell cs j = y at s o p children ⊢
    cases x; cases y; exact Record.mk.injEq .. |>.mpr ⟨s,o,p,children⟩
  have image : cs[i] = cs[j] := by simpa [cell,a,b] using row
  exact (nd.idxOf_getElem _ a).symm.trans
    ((congrArg (fun x => cs.idxOf x) image).trans (nd.idxOf_getElem _ b))
termination_by cs.length - i
decreasing_by simp only [id]; omega

def directory (ds : List Record) := roots ds (List.range ds.length)
def find (cs ds : List Record) (i : Nat) := (directory ds).idxOf (term cs i)

theorem found (w : Depth.Valid ds) (nd : ds.Nodup)
    (b : j < ds.length) (e : term cs i = term ds j) : find cs ds i = j := by
  have mem : term ds j ∈ directory ds := List.mem_map_of_mem (List.mem_range.mpr b)
  have bound := List.idxOf_lt_length_of_mem mem
  have eq := List.getElem_idxOf bound
  have lt := bound
  simp only [directory,roots,List.length_map,List.length_range] at lt
  simp only [directory,roots,List.getElem_map,List.getElem_range] at eq
  rw [find,e]
  exact unique w nd lt b eq

theorem existsAt (same : roots cs xs = roots ds ys) (a : i ∈ xs) :
    ∃ j ∈ ys, term cs i = term ds j := by
  have mem : term cs i ∈ roots cs xs := List.mem_map_of_mem a
  rw [same] at mem
  obtain ⟨j,b,e⟩ := List.mem_map.mp mem
  exact ⟨j,b,e.symm⟩

theorem partner (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs)
    (s : starts ds ss) (same : roots cs rs = roots ds ss) (a : Reach cs rs i) :
    ∃ j, Reach ds ss j ∧ term cs i = term ds j := by
  induction a with
  | root x =>
    obtain ⟨j,b,e⟩ := existsAt same x
    exact ⟨j,.root b,e⟩
  | @edge i x c live hc hx ih =>
    obtain ⟨j,b,e⟩ := ih
    have k := (parts v w (reachBound v r live) (reachBound w s b) e).2.2.2
    have z : x ∈ edges cs i := by simpa [edges,cell,hc] using hx
    obtain ⟨y,hy,t⟩ := existsAt k z
    exact ⟨y,Fixed.child w s b hy,t⟩

def bind (xs : List Nat) (f : Nat → Nat) := xs.map fun i => (i,f i)
def table (cs ds : List Record) (rs : List Nat) :=
  bind (Import.walk cs rs).order (find cs ds)

theorem lookup (xs : List Nat) (f : Nat → Nat) (i : Nat) :
    (bind xs f).lookup i = if i ∈ xs then some (f i) else none := by
  induction xs with
  | nil => simp [bind]
  | cons x xs ih =>
    by_cases eq : i = x
    · simp [bind,eq]
    simp [bind] at ih
    simp [bind,List.lookup,eq,ih,show (i == x) = false by simp [eq]]

theorem seenAt (v : Depth.Valid cs) (r : starts cs rs) :
    seen (table cs ds rs) i = true ↔ Reach cs rs i := by
  simp [seen,table,lookup,←Import.domain v r]

theorem slotAt (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs)
    (nd : ds.Nodup) (a : Reach cs rs i) (b : j < ds.length)
    (e : term cs i = term ds j) : slot (table cs ds rs) i = j := by
  simp [slot,table,lookup,(Import.domain v r).mpr a,found w nd b e]

theorem copyRow (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs)
    (s : starts ds ss) (nd : ds.Nodup) (same : roots cs rs = roots ds ss)
    (a : Reach cs rs i) :
    ds[slot (table cs ds rs) i]? = some (move (table cs ds rs) (cell cs i)) := by
  obtain ⟨j,b,e⟩ := partner v w r s same a
  have bi := reachBound v r a
  have bj := reachBound w s b
  obtain ⟨special,odd,payload,children⟩ := parts v w bi bj e
  have refs := align (f := slot (table cs ds rs)) children (fun _ hx _ hy eq =>
    slotAt v w r nd (Fixed.child v r a hx) (Visit.forward w bj hy).2 eq)
  rw [slotAt v w r nd a bj e,Visit.listed bj]
  unfold edges at refs
  simp [move,refs,special,odd,payload]

theorem certificate (v : Depth.Valid cs) (p : Depth.Plain cs) (w : Depth.Valid ds)
    (q : Depth.Plain ds) (r : starts cs rs) (s : starts ds ss) (ne : rs ≠ [])
    (nd : ds.Nodup) (all : ∀ j < ds.length, Reach ds ss j) (same : roots cs rs = roots ds ss) :
    Valid cs ds rs ss (table cs ds rs) := by
  have live : ∀ i, Reach cs rs i → seen (table cs ds rs) i = true :=
    fun _ a => (seenAt v r).mpr a
  refine ⟨ne,v,p,w,q,fun i hi => ⟨r i hi,live _ (.root hi)⟩,?_,?_,?_,?_⟩
  · exact align same (fun _ hi _ hj eq => slotAt v w r nd (.root hi) (s _ hj) eq)
  · rintro ⟨c,i⟩ h yes
    have hc := Reindex.listed h
    have a : Reach cs rs i := (seenAt v r).mp yes
    refine ⟨fun j hj => live j (.edge a hc hj),?_⟩
    simpa [cell,hc] using copyRow v w r s nd same a
  · rintro ⟨c,i⟩ h
    exact Import.incomingOf v r live ((seenAt v r).mp (activeIff.mp h).2.2)
  rintro ⟨d,j⟩ h
  have bj := (List.getElem?_eq_some_iff.mp (Reindex.listed h)).choose
  obtain ⟨i,a,e⟩ := partner w v s r same.symm (all j bj)
  have bi := reachBound v r a
  exact List.mem_map.mpr ⟨_, activeIff.mpr ⟨Visit.listed bi,bi,live _ a⟩,slotAt v w r nd a bj e.symm⟩

structure Good (cs : List Record) (rs : List Nat) : Prop where
  valid : Depth.Valid cs
  plain : Depth.Plain cs
  starts : Visit.starts cs rs
  nonempty : rs ≠ []

variable (a : Good cs rs) (b : Good ds ss)
include a

theorem initial : Valid cs (Import.post cs rs).2 rs (Import.post cs rs).1
    (Import.walk cs rs).order.zipIdx := Import.postValid a.valid a.plain a.starts a.nonempty

theorem loaded :
    roots cs rs = roots (Import.load cs rs).2 (Import.load cs rs).1 :=
  (ordered (initial a)).trans (ordered (Import.loaded (initial a)))

theorem canonical :
    roots cs rs = roots (Fixed.canonical cs rs).2 (Fixed.canonical cs rs).1 := by
  have h := Import.loaded (initial a)
  have s := Graph.rootedIff.mp (Graph.targetRoots h)
  exact (loaded a).trans (ordered (Visit.certificate h.dst h.dstPlain s.2 s.1 _))

include b

theorem derived (e : roots cs rs = roots ds ss) :
    let q := Import.load ds ss
    Valid cs q.2 rs q.1 (table cs q.2 rs) := by
  have h := Import.loaded (initial b)
  have s := Graph.rootedIff.mp (Graph.targetRoots h)
  exact certificate a.valid a.plain h.dst h.dstPlain a.starts s.2 a.nonempty
    (Import.noDuplicates b.valid b.plain b.starts b.nonempty) (fun _ bound => noDead h bound)
    (e.trans (loaded b))

theorem sameLoad : roots cs rs = roots ds ss ↔ Import.load cs rs = Import.load ds ss := by
  constructor
  · intro e
    exact (Fixed.invariant (derived a b e)).trans (Fixed.compacted b.valid b.plain b.starts b.nonempty)
  intro e
  rw [loaded a,loaded b,e]

theorem sameTable :
    roots cs rs = roots ds ss ↔ Fixed.canonical cs rs = Fixed.canonical ds ss := by
  constructor
  · intro e
    simp only [Fixed.canonical,(sameLoad a b).mp e]
  intro e
  rw [canonical a,canonical b,e]

theorem sameBytes (e : roots cs rs = roots ds ss) (k : Frames.Kind) (crc : Bool) :
    Import.encode cs rs k crc = Import.encode ds ss k crc := by
  simp only [Import.encode,(sameLoad a b).mp e]

omit a b in
theorem header (k : Frames.Kind) (crc : Bool) (w z : Nat) (rs : List Nat) (cs : List Record) :
    let raw := Frames.write k crc w z rs cs
    (raw[4]?,raw[5]?) =
      (some (match k with
        | .basic idx => Frame.flag idx crc w
        | .cache => Frame.flag true crc w + 32), some z) := by
  cases k <;> cases crc <;> rfl

omit a b in
theorem widthEq {w z u l : Nat} {k : Frames.Kind} {crc : Bool}
    (h : Frames.write k crc w z rs cs = Frames.write k crc u l ss ds) :
    (w,z) = (u,l) := by
  have eq := congrArg (fun raw => (raw[4]?,raw[5]?)) h
  rw [header,header] at eq
  cases k <;> simp [Frame.flag] at eq ⊢ <;> omega

theorem exactBytes (k : Frames.Kind) (crc : Bool) (w z u l : Nat)
    (f : Frames.fits k w z rs cs) (g : Frames.fits k u l ss ds) :
    roots cs rs = roots ds ss ↔ Import.encode cs rs k crc = Import.encode ds ss k crc := by
  refine ⟨fun e => sameBytes a b e k crc,?_⟩
  intro eq
  have qa := Fixed.readBack a.valid a.plain a.starts a.nonempty k crc w z f
  have qb := Fixed.readBack b.valid b.plain b.starts b.nonempty k crc u l g
  have widths : Fixed.widths k cs rs = Fixed.widths k ds ss := widthEq (k:=k) (crc:=crc)
    (cs := (Fixed.canonical cs rs).2) (rs := (Fixed.canonical cs rs).1)
    (ds := (Fixed.canonical ds ss).2) (ss := (Fixed.canonical ds ss).1) eq
  dsimp only at qa qb
  rw [widths,eq,qb] at qa
  exact (sameTable a b).mpr (Option.some.inj qa.symm)

theorem sourceFrames {k : Frames.Kind} {crc : Bool} {w z u l : Nat} {left right : List Nat}
    (x : Frames.read k crc w z left = some (rs,cs))
    (y : Frames.read k crc u l right = some (ss,ds))
    (p : Inverse.Bytes left) (q : Inverse.Bytes right)
    (m : Inverse.Widths w z) (n : Inverse.Widths u l) :
    roots cs rs = roots ds ss ↔
      Fixed.replay k crc w z left k crc = Fixed.replay k crc u l right k crc := by
  have f := ((Frames.readIff p m).mp x).1
  have g := ((Frames.readIff q n).mp y).1
  simp only [Fixed.replayEq,Fixed.transcode,x,y,Option.map_some,Option.some.injEq]
  exact exactBytes a b k crc w z u l f g

theorem observations (e : roots cs rs = roots ds ss) (hash : Roots.Hash) :
    rs.map (Depth.value cs hash) = ss.map (Depth.value ds hash) := by
  rw [Import.rootsEq a.valid a.plain a.starts a.nonempty,
      Import.rootsEq b.valid b.plain b.starts b.nonempty,(sameLoad a b).mp e]

omit a b in
theorem goodIff : (plain cs && Graph.rooted rs cs) = true ↔ Good cs rs := by
  rw [Bool.and_eq_true,plainIff,Graph.rootedIff]
  exact ⟨fun ⟨⟨v,p⟩,ne,r⟩ => ⟨v,p,r,ne⟩,
    fun h => ⟨⟨h.valid,h.plain⟩,h.nonempty,h.starts⟩⟩

omit a b in
theorem plainInput {raw : List Nat} {w z : Nat}
    (read : Frames.read (.basic false) false w z raw = some (rs,cs))
    (ok : (plain cs && Graph.rooted rs cs) = true) :
    Fixed.replay (.basic false) false w z raw (.basic false) false =
      some (Import.encode cs rs (.basic false) false) ∧
    roots cs rs = roots (Fixed.canonical cs rs).2 (Fixed.canonical cs rs).1 :=
  ⟨by simp only [Fixed.replayEq,Fixed.transcode,read,Option.map_some],canonical (goodIff.mp ok)⟩

end Cells.Forest

#print axioms Cells.Forest.unpack
#print axioms Cells.Forest.stable
#print axioms Cells.Forest.expand
#print axioms Cells.Forest.parts
#print axioms Cells.Forest.preserve
#print axioms Cells.Forest.enough
#print axioms Cells.Forest.mapped
#print axioms Cells.Forest.ordered
#print axioms Cells.Forest.align
#print axioms Cells.Forest.unique
#print axioms Cells.Forest.found
#print axioms Cells.Forest.existsAt
#print axioms Cells.Forest.partner
#print axioms Cells.Forest.lookup
#print axioms Cells.Forest.seenAt
#print axioms Cells.Forest.slotAt
#print axioms Cells.Forest.copyRow
#print axioms Cells.Forest.certificate
#print axioms Cells.Forest.initial
#print axioms Cells.Forest.loaded
#print axioms Cells.Forest.canonical
#print axioms Cells.Forest.derived
#print axioms Cells.Forest.sameLoad
#print axioms Cells.Forest.sameTable
#print axioms Cells.Forest.sameBytes
#print axioms Cells.Forest.header
#print axioms Cells.Forest.widthEq
#print axioms Cells.Forest.exactBytes
#print axioms Cells.Forest.sourceFrames
#print axioms Cells.Forest.observations
#print axioms Cells.Forest.goodIff
#print axioms Cells.Forest.plainInput


namespace Cells.Special
open Roots

-- Observations are level-zero (depth, digest) pairs supplied by the caller.
def depthBytes (x : Observation) := [x.1 / 256, x.1 % 256]
def entry (x : Observation) := x.2 ++ depthBytes x
def good (x : Observation) := x.1 < 65536 ∧ x.2.length = 32 ∧ Inverse.Bytes x.2
def valid (xs : List Observation) := ∀ x ∈ xs, good x
def table (xs : List Observation) := xs.flatMap entry
def fields (xs : List Observation) := xs.flatMap Prod.snd ++ xs.flatMap depthBytes

variable {xs ys : List Observation} {x y : Observation} {c : Record}
  {i j k : Nat} {bs : List Nat}

theorem depth (h : good x) : Inverse.Bytes (depthBytes x) := by
  have := h.1
  simp [Inverse.Bytes,depthBytes]
  omega

theorem value (x : Observation) :
    x.1 / 256 * 256 + x.1 % 256 = x.1 := by omega

theorem depthEq : depthBytes x = depthBytes y ↔ x.1 = y.1 := by
  simp only [depthBytes,List.cons.injEq]
  constructor
  · rintro ⟨a,b,_⟩
    have := value x
    have := value y
    omega
  intro e
  simp [e]

theorem size (h : good x) : (entry x).length = 34 := by
  simp [entry,depthBytes,h.2.1]

theorem tail (h : valid (x::xs)) : valid xs := fun a ha => h a (by simp [ha])

theorem bytes (h : valid xs) : (table xs).length = 34*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (entry x ++ table xs).length = _
    rw [List.length_append,size (h x (by simp)),ih (tail h),List.length_cons]
    omega

theorem atSlot (h : valid xs) (e : xs[i]? = some x) :
    ∃ suffix, (table xs).drop (34*i) = entry x ++ suffix := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y xs ih =>
    cases i with
    | zero =>
      simp at e
      subst y
      exact ⟨table xs,rfl⟩
    | succ i =>
      obtain ⟨s,eq⟩ := ih (tail h) (by simpa using e)
      refine ⟨s,?_⟩
      change (entry y ++ table xs).drop (34*(i+1)) = _
      rw [show 34*(i+1) = (entry y).length+34*i by rw [size (h y (by simp))];omega,
        ←List.drop_drop,List.drop_left,eq]

theorem splits (g : good x) (s : List Nat) :
    (entry x ++ s).take 32 = x.2 ∧ ((entry x ++ s).drop 32).take 2 = depthBytes x := by
  rw [entry,List.append_assoc,←g.2.1,List.take_left,List.drop_left]
  exact ⟨rfl,by rfl⟩

theorem child (h : valid xs) (e : xs[i]? = some x) (c : Record) (j : Nat) :
    childMatches (table xs) c j i = true ↔
      (c.payload.drop (1+32*j)).take 32 = x.2 ∧
      (c.payload.drop (1+32*c.refs.length+2*j)).take 2 = depthBytes x := by
  obtain ⟨s,a⟩ := atSlot h e
  have b := (List.getElem?_eq_some_iff.mp e).choose
  have g := h _ (List.mem_of_getElem? e)
  have bound : 34*i+34 ≤ (table xs).length := by rw [bytes h];omega
  simp only [childMatches,a,bound,decide_true,Bool.true_and,Bool.and_eq_true,beq_iff_eq,
    (splits g s).1,(splits g s).2]

theorem absent (h : valid xs) (b : xs.length ≤ i) (c : Record) (j : Nat) :
    childMatches (table xs) c j i = false := by
  have nb : ¬34*i+34 ≤ (table xs).length := by rw [bytes h];omega
  simp [childMatches,nb]

theorem recover {payload : List Nat} {n : Nat} (e : bs.take n = payload) :
    bs = payload ++ bs.drop n := by rw [←e,List.take_append_drop]

theorem chunk (h : bs.length = n) (rest : List Nat) :
    (bs ++ rest).take n = bs ∧ (bs ++ rest).drop n = rest := by
  subst n
  exact ⟨List.take_left,List.drop_left⟩

theorem single (h : valid xs) (e : xs[i]? = some x)
    (a : bs.length = 34) :
    childMatches (table xs) ⟨true,false,3 :: bs,[i]⟩ 0 i = true ↔ bs = entry x := by
  rw [child h e]
  change bs.take 32 = x.2 ∧ (bs.drop 32).take 2 = depthBytes x ↔ _
  constructor
  · rintro ⟨p,q⟩
    rw [List.take_of_length_le (by simp [a])] at q
    exact (recover p).trans (by rw [q]; rfl)
  rintro rfl
  have g := h x (List.mem_of_getElem? e)
  rw [entry,(chunk g.2.1 _).1,(chunk g.2.1 _).2]
  exact ⟨rfl,rfl⟩

theorem pair (h : valid xs) (e : xs[i]? = some x) (f : xs[j]? = some y)
    (a : bs.length = 68) :
    childrenMatch (table xs) ⟨true,false,4 :: bs,[i,j]⟩ = true ↔ bs = fields [x,y] := by
  rw [update_children _ _ i j rfl rfl,Bool.and_eq_true,child h e,child h f]
  change (bs.take 32 = x.2 ∧ (bs.drop 64).take 2 = depthBytes x) ∧
    ((bs.drop 32).take 32 = y.2 ∧ (bs.drop 66).take 2 = depthBytes y) ↔ _
  have form : fields [x,y] = x.2 ++ (y.2 ++ (depthBytes x ++ depthBytes y)) := by
    simp [fields,List.append_assoc]
  rw [form]
  constructor
  · rintro ⟨⟨p,q⟩,u,v⟩
    have k := recover u
    have l := recover q
    rw [List.drop_drop] at k l
    rw [List.take_of_length_le (by simp [a])] at v
    exact (recover p).trans (by rw [k,l,v])
  intro eq
  have gx := (h x (List.mem_of_getElem? e)).2.1
  have gy := (h y (List.mem_of_getElem? f)).2.1
  have s : bs.drop 32 = y.2 ++ (depthBytes x ++ depthBytes y) := by
    rw [eq,(chunk gx _).2]
  have t : bs.drop 64 = depthBytes x ++ depthBytes y := by
    rw [show 64 = 32+32 from rfl,←List.drop_drop,s,(chunk gy _).2]
  rw [show 66 = 64+2 from rfl,←List.drop_drop,t,s,eq,(chunk gx _).1,(chunk gy _).1]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

def judge (xs : List Observation) (c : Record) :=
  c.layout && childrenMatch (table xs) c

theorem library (xs : List Observation) (bs : List Nat) :
    judge xs ⟨true,false,2::bs,[]⟩ = true ↔ bs.length = 32 := by
  simp [judge,Record.layout,shape,childrenMatch]
  omega

theorem proof (h : valid xs) (i : Nat) (bs : List Nat) :
    judge xs ⟨true,false,3::bs,[i]⟩ = true ↔
      ∃ x, xs[i]? = some x ∧ bs = entry x := by
  rw [judge,Bool.and_eq_true,proof_child _ _ i rfl rfl,layout_iff _ rfl]
  simp only [List.headD_cons,List.length_cons,List.length_nil]
  cases e : xs[i]? with
  | none =>
    rw [absent h (List.getElem?_eq_none_iff.mp e)]
    simp
  | some x =>
    have g := h x (List.mem_of_getElem? e)
    by_cases a : bs.length = 34
    · rw [single h e a]
      simp [a]
    have b : bs ≠ entry x := fun eq => a (eq ▸ size g)
    simp [b]
    omega

theorem update (h : valid xs) (i j : Nat) (bs : List Nat) :
    judge xs ⟨true,false,4::bs,[i,j]⟩ = true ↔
      ∃ x y, xs[i]? = some x ∧ xs[j]? = some y ∧ bs = fields [x,y] := by
  rw [judge,Bool.and_eq_true,layout_iff _ rfl]
  cases e : xs[i]? with
  | none =>
    rw [update_children _ _ i j rfl rfl,absent h (List.getElem?_eq_none_iff.mp e)]
    simp
  | some x =>
    cases f : xs[j]? with
    | none =>
      rw [update_children _ _ i j rfl rfl,absent h (List.getElem?_eq_none_iff.mp f)]
      simp
    | some y =>
      by_cases a : bs.length = 68
      · rw [pair h e f a]
        simp [a]
      have len : (fields [x,y]).length = 68 := by
        simp [fields,depthBytes,(h x (List.mem_of_getElem? e)).2.1,(h y (List.mem_of_getElem? f)).2.1]
      have b : bs ≠ fields [x,y] := fun eq => a (eq ▸ len)
      simp [b]
      omega

-- The C++ checker loads a big-endian number, the Rust reader compares
-- two bytes. These tests agree for every bounded byte pair.
theorem depthCompare (hi lo : Nat) (loByte : lo < 256) (x : Observation) :
    hi * 256 + lo = x.1 ↔ [hi,lo] = depthBytes x := by
  simp [depthBytes,List.cons.injEq]
  omega

theorem matchedDepth (h : good x) (hi lo : Nat) (low : lo < 256)
    (eq : hi*256+lo = x.1) : hi < 256 ∧ [hi,lo] = depthBytes x :=
  ⟨by have := h.1;omega,(depthCompare hi lo low x).mp eq⟩

theorem layout (special : c.special = true) (bits : Nat)
    (size : c.payload.length = (bits+7)/8) (flag : c.odd = decide (bits%8 ≠ 0)) :
    c.layout = shape (c.payload.headD 0) bits c.refs.length := by
  apply Bool.eq_iff_iff.mpr
  rw [layout_iff c special,shape_iff]
  simp only [flag,size,decide_eq_false_iff_not]
  omega

theorem ruledOut (special : c.special = true) (bits : Nat)
    (size : c.payload.length = (bits+7)/8) (flag : c.odd = decide (bits%8 ≠ 0))
    (deny : shape (c.payload.headD 0) bits c.refs.length = false) (xs : List Observation) :
    judge xs c = false := by simp only [judge,layout special bits size flag,deny,Bool.false_and]

theorem repeated (h : valid xs) (e : xs[i]? = some x) (bs : List Nat) :
    judge xs ⟨true,false,4::bs,[i,i]⟩ = true ↔
      bs = x.2 ++ x.2 ++ depthBytes x ++ depthBytes x := by
  rw [update h]
  simp [e,fields,List.append_assoc]

theorem grouped (x y : Observation) :
    fields [x,y] = x.2 ++ y.2 ++ depthBytes x ++ depthBytes y := by
  simp [fields,List.append_assoc]

theorem exactProof (h : valid xs) (e : xs[i]? = some x) (bs : List Nat) :
    judge xs ⟨true,false,3::bs,[i]⟩ = true ↔ bs = entry x := by
  rw [proof h]
  simp [e]

theorem exactUpdate (h : valid xs) (e : xs[i]? = some x) (f : xs[j]? = some y)
    (bs : List Nat) :
    judge xs ⟨true,false,4::bs,[i,j]⟩ = true ↔ bs = fields [x,y] := by
  rw [update h]
  simp [e,f]

theorem changedByte (h : valid xs) (e : xs[i]? = some x) (f : xs[j]? = some y)
    (bs : List Nat) (diff : bs[k]? ≠ (fields [x,y])[k]?) :
    judge xs ⟨true,false,4::bs,[i,j]⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact diff (congrArg (fun data => data[k]?) ((exactUpdate h e f bs).mp ok))

theorem swapped (h : valid xs) (e : xs[i]? = some x) (f : xs[j]? = some y) :
    judge xs ⟨true,false,4::fields [y,x],[i,j]⟩ = true ↔ x = y := by
  rw [exactUpdate h e f]
  constructor
  · intro eq
    have gx := h _ (List.mem_of_getElem? e)
    have gy := h _ (List.mem_of_getElem? f)
    have hash := congrArg (List.take 32) eq
    simp only [grouped,List.append_assoc,(chunk gx.2.1 _).1,(chunk gy.2.1 _).1] at hash
    have dep := congrArg (fun bs => (bs.drop 64).take 2) eq
    rw [show 64 = 32+32 from rfl] at dep
    simp only [grouped,List.append_assoc,←List.drop_drop,(chunk gx.2.1 _).2,
      (chunk gy.2.1 _).2] at dep
    have q : depthBytes y = depthBytes x := dep
    exact Prod.ext (depthEq.mp q.symm) hash.symm
  rintro rfl
  rfl

-- A parsed proof or update checks exactly the serialized child fields.
variable {cs : List Record} {rs : List Nat} {w z : Nat}
def accepted (xs : List Observation) (cs : List Record) :=
  xs.length == cs.length && cs.all (judge xs)

theorem parsed (ok : accepted xs cs = true) (mem : c ∈ cs) :
    c.layout = true ∧ childrenMatch (table xs) c = true := by
  simp only [accepted,Bool.and_eq_true,List.all_eq_true,judge] at ok
  exact ok.2 c mem

theorem missing (h : xs.length ≠ cs.length) : accepted xs cs = false := by
  simp [accepted,h]

theorem roundTrip (xs : List Observation) (mode : Frames.Kind) (crc : Bool)
    (f : Frames.fits mode w z rs cs) :
    (Frames.read mode crc w z (Frames.write mode crc w z rs cs)).map
      (fun pair => accepted xs pair.2) = some (accepted xs cs) := by
  rw [Frames.reads f crc]; rfl

theorem readProof (h : valid xs) (mode : Frames.Kind) (crc : Bool)
    (f : Frames.fits mode w z rs cs)
    (mem : (⟨true,false,3::bs,[i]⟩ : Record) ∈ cs)
    (ok : (Frames.read mode crc w z (Frames.write mode crc w z rs cs)).map
      (fun pair => accepted xs pair.2) = some true) :
    ∃ x, xs[i]? = some x ∧ bs = entry x := by
  rw [roundTrip xs mode crc f] at ok
  exact (proof h i bs).mp (by rw [judge,Bool.and_eq_true]; exact parsed (Option.some.inj ok) mem)

theorem readUpdate (h : valid xs) (mode : Frames.Kind) (crc : Bool)
    (f : Frames.fits mode w z rs cs)
    (mem : (⟨true,false,4::bs,[i,j]⟩ : Record) ∈ cs)
    (ok : (Frames.read mode crc w z (Frames.write mode crc w z rs cs)).map
      (fun pair => accepted xs pair.2) = some true) :
    ∃ x y, xs[i]? = some x ∧ xs[j]? = some y ∧ bs = fields [x,y] := by
  rw [roundTrip xs mode crc f] at ok
  exact (update h i j bs).mp (by rw [judge,Bool.and_eq_true]; exact parsed (Option.some.inj ok) mem)

end Cells.Special

#print axioms Cells.Special.depth
#print axioms Cells.Special.value
#print axioms Cells.Special.depthEq
#print axioms Cells.Special.size
#print axioms Cells.Special.tail
#print axioms Cells.Special.bytes
#print axioms Cells.Special.atSlot
#print axioms Cells.Special.splits
#print axioms Cells.Special.child
#print axioms Cells.Special.absent
#print axioms Cells.Special.recover
#print axioms Cells.Special.chunk
#print axioms Cells.Special.single
#print axioms Cells.Special.pair
#print axioms Cells.Special.library
#print axioms Cells.Special.proof
#print axioms Cells.Special.update
#print axioms Cells.Special.depthCompare
#print axioms Cells.Special.matchedDepth
#print axioms Cells.Special.layout
#print axioms Cells.Special.ruledOut
#print axioms Cells.Special.repeated
#print axioms Cells.Special.grouped
#print axioms Cells.Special.exactProof
#print axioms Cells.Special.exactUpdate
#print axioms Cells.Special.changedByte
#print axioms Cells.Special.swapped
#print axioms Cells.Special.parsed
#print axioms Cells.Special.missing
#print axioms Cells.Special.roundTrip
#print axioms Cells.Special.readProof
#print axioms Cells.Special.readUpdate


namespace Cells.Admit
open Roots Visit

-- Only depth is projected to a plain graph. Original flags remain in
-- the field checks and in every representation passed to the digest.
def plain (c : Record) : Record := {c with special := false}
def strip (cs : List Record) := cs.map plain

variable {cs ds : List Record} {c : Record} {i j : Nat} {rs : List Nat}
  {xs ys : List Observation} {hash : Hash}

theorem plainRows (cs : List Record) : Depth.Plain (strip cs) := by
  intro c h
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem listed (e : cs[i]? = some c) : (strip cs)[i]? = some (plain c) := by
  simp [strip,e]

theorem forward (v : Depth.Valid cs) : Depth.Valid (strip cs) := by
  rintro ⟨d,i⟩ h j hj
  have e := Reindex.listed h
  rw [strip,List.getElem?_map] at e
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp e
  simpa [strip] using v _ (Depth.listed hc) j hj

theorem arcs (cs : List Record) : Depth.graph (strip cs) = Depth.graph cs := by
  have aux : ∀ xs : List Record, ∀ n : Nat,
      ((strip xs).zipIdx n).flatMap Depth.block = (xs.zipIdx n).flatMap Depth.block := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih =>
      intro n
      simp only [strip,List.map_cons,List.zipIdx_cons,List.flatMap_cons]
      exact congrArg (Depth.block (x,n) ++ ·) (ih (n+1))
  exact aux cs 0

theorem scan (n b : Nat) (cs : List Record) :
    Graph.scan n b (strip cs) = Graph.scan n b cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change Graph.scan n b (plain c :: strip cs) = _
    rw [Graph.scanCons,Graph.scanCons,ih]
    rfl

theorem suffix (b : Nat) (cs : List Record) :
    Graph.suffixBound (strip cs) b = Graph.suffixBound cs b := by
  unfold Graph.suffixBound
  rw [scan,show (strip cs).length = cs.length by simp [strip]]

theorem scans (v : Depth.Valid cs) (b : Nat) :
    Depth.check cs.length b (Depth.graph cs) = Graph.suffixBound cs b ∧
    Depth.check cs.length b (Depth.dual (Depth.graph cs)) = Graph.suffixBound cs b := by
  have h := Graph.scans (forward v) (plainRows cs) b
  rwa [arcs,suffix,show (strip cs).length = cs.length by simp [strip]] at h

theorem deterministic (v : Depth.Valid cs) (b : Nat) (table : List Nat) :
    Graph.validGraph table cs b = some (Graph.structural table cs && Graph.suffixBound cs b) := by
  obtain ⟨x,y⟩ := scans v b
  simp only [Graph.validGraph,x,y]
  cases Graph.structural table cs <;> simp

theorem noLinks (bad : ¬Depth.Valid cs) (b : Nat) (table : List Nat) :
    Graph.validGraph table cs b = some false := by
  have no : Graph.structural table cs = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    simp only [Graph.structural,Bool.and_eq_true,List.all_eq_true,Cells.forward,
      decide_eq_true_eq] at ok
    exact bad (fun p hp => (ok.2 p hp).1.2)
  simp [Graph.validGraph,no]

theorem agreed (cs : List Record) (b : Nat) (table : List Nat) :
    (Graph.validGraph table cs b).isSome = true := by
  by_cases v : Depth.Valid cs
  · simp [deterministic v]
  simp [noLinks v]

def view (xs : List Observation) (i : Nat) := xs[i]?.getD (0,[])
def kids (xs : List Observation) (c : Record) := c.refs.map (view xs)

def reprBytes (c : Record) (children : List Observation) :=
  [c.refs.length + 8*c.special.toNat,2*c.payload.length-c.odd.toNat] ++ c.payload ++
  children.flatMap Special.depthBytes ++ children.flatMap Prod.snd

def height (children : List Observation) := (children.map (fun x => x.1+1)).foldl max 0
def calculate (hash : Hash) (xs : List Observation) (c : Record) : Observation :=
  (height (kids xs c), hash (reprBytes c (kids xs c)))

structure Consistent (hash : Hash) (cs : List Record) (xs : List Observation) : Prop where
  size : xs.length = cs.length
  valid : Special.valid xs
  row : ∀ i c, cs[i]? = some c → view xs i = calculate hash xs c

theorem ordinary (c : Record) (children : List Observation) (h : c.special = false) :
    reprBytes c children = preimage c children := by
  simp [reprBytes,preimage,h]
  rfl

theorem lookup (h : Consistent hash cs xs) (a : i < cs.length) :
    xs[i]? = some (view xs i) := by
  have hi : i < xs.length := by rw [h.size];exact a
  simp [view,hi]

theorem child (h : Consistent hash cs xs) (e : cs[i]? = some c)
    (a : c.refs[j]? = some k) (v : Depth.Valid cs) :
    (kids xs c)[j]? = xs[k]? := by
  rw [kids,List.getElem?_map,a,lookup h (v _ (Depth.listed e) k (List.mem_of_getElem? a)).2]
  rfl

theorem uniqueAt {i : Nat} (v : Depth.Valid cs) (h : Consistent hash cs xs)
    (k : Consistent hash cs ys) (b : i < cs.length) : view xs i = view ys i := by
  rw [h.row i _ (Visit.listed b),k.row i _ (Visit.listed b)]
  have eq : kids xs (cell cs i) = kids ys (cell cs i) := by
    refine List.map_congr_left ?_
    intro j hj
    obtain ⟨lt,hj'⟩ := Visit.forward v b hj
    exact uniqueAt v h k hj'
  simp only [calculate,eq]
termination_by cs.length - i
decreasing_by omega

theorem unique (v : Depth.Valid cs) (h : Consistent hash cs xs)
    (k : Consistent hash cs ys) : xs = ys := by
  apply List.ext_getElem?; intro i
  by_cases b : i < cs.length
  · rw [lookup h b,lookup k b,uniqueAt v h k b]
  rw [List.getElem?_eq_none_iff.mpr (by rw [h.size]; omega),
    List.getElem?_eq_none_iff.mpr (by rw [k.size]; omega)]

theorem depth {i : Nat} (v : Depth.Valid cs) (h : Consistent hash cs xs) (a : i < cs.length) :
    (view xs i).1 = Depth.depth (strip cs) (fun _ => []) i := by
  have e := Visit.listed a
  have all : (edges cs i).map (fun j => (view xs j).1 + 1) =
      (edges cs i).map (fun j => Depth.depth (strip cs) (fun _ => []) j + 1) := by
    refine List.map_congr_left ?_
    intro j hj
    obtain ⟨lt,b⟩ := Visit.forward v a hj
    rw [depth v h b]
  rw [h.row _ _ e,Depth.depth,Depth.valueEq (forward v) (plainRows cs) _ (listed e)]
  unfold edges Depth.depth at all
  simp only [calculate,height,kids,plain,combine,List.map_map,Function.comp_def,all]
termination_by cs.length - i
decreasing_by omega

theorem bounded (v : Depth.Valid cs) (h : Consistent hash cs xs) (b : Nat) :
    Graph.suffixBound cs b = true ↔ ∀ i, i < cs.length → (view xs i).1 ≤ b := by
  rw [←suffix,Graph.suffixIff (forward v) (plainRows cs) (fun _ => []),
    show (strip cs).length = cs.length by simp [strip]]
  exact forall_congr' fun _ => forall_congr' fun a => by rw [depth v h a]

theorem structural (v : Depth.Valid cs) (h : Consistent hash cs xs) (ne : cs ≠ []) :
    Graph.structural (Special.table xs) cs = true ↔
      ∀ c ∈ cs, Special.judge xs c = true ∧ Graph.complete c = true := by
  simp only [Graph.structural,Special.bytes h.valid,h.size,beq_self_eq_true,Bool.or_true,
    Bool.true_and,Bool.and_eq_true,Bool.not_eq_true',show cs.isEmpty = false ↔ cs ≠ [] by simp,
    List.all_eq_true,Cells.forward,decide_eq_true_eq,Special.judge]
  constructor
  · intro all c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have j := all.2 _ (Depth.listed (i := i) (c := cs[i]) (by simp))
    exact ⟨j.1.1,j.2⟩
  intro all
  refine ⟨ne,?_⟩
  rintro ⟨c,i⟩ hi
  have m := all c (List.mem_of_getElem? (Reindex.listed hi))
  exact ⟨⟨m.1,v _ hi⟩,m.2⟩

def allowed (rs : List Nat) (cs : List Record) (xs : List Observation) (limit : Nat) :=
  Graph.rooted rs cs && Graph.validGraph (Special.table xs) cs limit == some true

theorem accepted (h : Consistent hash cs xs) (rs : List Nat) (limit : Nat) :
    allowed rs cs xs limit = true ↔
      (rs ≠ [] ∧ Visit.starts cs rs) ∧ Depth.Valid cs ∧
      (∀ c ∈ cs, Special.judge xs c = true ∧ Graph.complete c = true) ∧
      ∀ i, i < cs.length → (view xs i).1 ≤ limit := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq]
  by_cases r : Graph.rooted rs cs = true
  · by_cases v : Depth.Valid cs
    · rw [deterministic v,Option.some.injEq,Bool.and_eq_true,structural v h (Graph.rootedNonempty r),
        bounded v h,Graph.rootedIff]
      simp [v,Visit.starts]
    simp [noLinks v,v]
  unfold Visit.starts
  rw [←Graph.rootedIff]
  simp [r]

theorem proofAt (h : Consistent hash cs xs) (ok : allowed rs cs xs limit = true)
    (e : (⟨true,false,3::bs,[i]⟩ : Record) ∈ cs) :
    bs = Special.entry (view xs i) := by
  have row := ((accepted h rs limit).mp ok).2.2.1 _ e
  obtain ⟨x,a,rfl⟩ := (Special.proof h.valid i bs).mp row.1
  simp [view,a]

theorem updateAt (h : Consistent hash cs xs) (ok : allowed rs cs xs limit = true)
    (e : (⟨true,false,4::bs,[i,j]⟩ : Record) ∈ cs) :
    bs = Special.fields [view xs i,view xs j] := by
  have row := ((accepted h rs limit).mp ok).2.2.1 _ e
  obtain ⟨x,y,a,b,rfl⟩ := (Special.update h.valid i j bs).mp row.1
  simp [view,a,b]

def read (mode : Frames.Kind) (crc : Bool) (w z limit : Nat)
    (xs : List Observation) (raw : List Nat) := do
  let (rs,cs) ← Frames.read mode crc w z raw
  if allowed rs cs xs limit then some (rs.map (view xs)) else none

theorem roundTrip (mode : Frames.Kind) (crc : Bool)
    (w z limit : Nat) (fit : Frames.fits mode w z rs cs) :
    read mode crc w z limit xs (Frames.write mode crc w z rs cs) =
      if allowed rs cs xs limit then some (rs.map (view xs)) else none := by
  simp [read,Frames.reads fit crc]

theorem complete (raw : List Nat) (mode : Frames.Kind) (crc : Bool) (w z limit : Nat)
    (decoded : Frames.read mode crc w z raw = some (rs,cs)) (h : Consistent hash cs xs) :
    read mode crc w z limit xs raw = some ys ↔
      (rs ≠ [] ∧ Visit.starts cs rs) ∧ Depth.Valid cs ∧
      (∀ c ∈ cs, Special.judge xs c = true ∧ Graph.complete c = true) ∧
      (∀ i, i < cs.length → (view xs i).1 ≤ limit) ∧ rs.map (view xs) = ys := by
  simp [read,decoded,accepted h,and_assoc]

-- The executable transcript shares one indexed table of child observations.
def inputAt (a : Array Observation) (c : Record) :=
  let children := c.refs.map fun i => a[i]?.getD (0,[])
  (height children,reprBytes c children)

def trace (cs : List Record) (xs : List Observation) := cs.map (inputAt xs.toArray)

theorem traceRow (xs : List Observation) (e : cs[i]? = some c) :
    (trace cs xs)[i]? = some (height (kids xs c),reprBytes c (kids xs c)) := by
  simp [trace,inputAt,kids,e]
  exact ⟨rfl,rfl⟩

def evaluate (hash : Hash) (cs : List Record) (xs : List Observation) :=
  (trace cs xs).map fun pair => (pair.1, hash pair.2)

theorem projected (xs : List Observation) (hash : Hash) (e : cs[i]? = some c) :
    (evaluate hash cs xs)[i]? = some (calculate hash xs c) := by
  rw [evaluate,List.getElem?_map,traceRow xs e]
  rfl

theorem fixed (h : Consistent hash cs xs) : evaluate hash cs xs = xs := by
  apply List.ext_getElem?
  intro i
  by_cases b : i < cs.length
  · rw [projected _ _ (Visit.listed b),lookup h b,h.row i _ (Visit.listed b)]
  rw [List.getElem?_eq_none_iff.mpr (by simp [evaluate,trace];omega),
    List.getElem?_eq_none_iff.mpr (by rw [h.size];omega)]

theorem observed (g : Special.valid xs) (eq : evaluate hash cs xs = xs) :
    Consistent hash cs xs := by
  have n := congrArg List.length eq
  refine ⟨by simpa [evaluate,trace] using n.symm,g,?_⟩
  intro i c e
  have r := projected xs hash e
  rw [eq] at r
  simp [view,r]

theorem uniqueTranscript (v : Depth.Valid cs) (x : Special.valid xs) (y : Special.valid ys)
    (a : evaluate hash cs xs = xs) (b : evaluate hash cs ys = ys) : xs = ys :=
  unique v (observed x a) (observed y b)

theorem overLimit (h : Consistent hash cs xs) (a : i < cs.length)
    (large : b < (view xs i).1) (rs : List Nat) :
    allowed rs cs xs b = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.not_le_of_gt large (((accepted h rs b).mp ok).2.2.2 i a)

theorem monotone (h : Consistent hash cs xs) (ok : allowed rs cs xs b = true)
    (le : b ≤ n) : allowed rs cs xs n = true := by
  rw [accepted h] at ok ⊢
  exact ⟨ok.1,ok.2.1,ok.2.2.1,fun j hj => Nat.le_trans (ok.2.2.2 j hj) le⟩

theorem rootOrder (h : Consistent hash cs xs) (ok : allowed rs cs xs b = true)
    (e : rs[i]? = some j) : (rs.map (view xs))[i]? = xs[j]? := by
  rw [List.getElem?_map,e,lookup h (((accepted h rs b).mp ok).1.2 j (List.mem_of_getElem? e))]
  rfl

-- Executable consistency check for any supplied digest operation.
def good (x : Observation) :=
  decide (x.1 < 65536) && x.2.length == 32 && x.2.all (· < 256)

def verify (hash : Hash) (cs : List Record) (xs : List Observation) :=
  xs.all good && evaluate hash cs xs == xs

theorem goodIff (x : Observation) : good x = true ↔ Special.good x := by
  simp [good,Special.good,Inverse.Bytes,and_assoc]

theorem verifyIff : verify hash cs xs = true ↔ Consistent hash cs xs := by
  simp only [verify,List.all_eq_true,goodIff,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun h => observed h.1 h.2,fun h => ⟨h.valid,fixed h⟩⟩

def certified (hash : Hash) (mode : Frames.Kind) (crc : Bool) (w z limit : Nat)
    (xs : List Observation) (raw : List Nat) := do
  let (rs,cs) ← Frames.read mode crc w z raw
  if verify hash cs xs && allowed rs cs xs limit then some (rs.map (view xs)) else none

theorem certifiedIff {mode : Frames.Kind} {crc : Bool} {raw : List Nat} {w z limit : Nat} :
    certified hash mode crc w z limit xs raw = some ys ↔
      ∃ rs cs, Frames.read mode crc w z raw = some (rs,cs) ∧
      Consistent hash cs xs ∧ (rs ≠ [] ∧ Visit.starts cs rs) ∧ Depth.Valid cs ∧
      (∀ c ∈ cs, Special.judge xs c = true ∧ Graph.complete c = true) ∧
      (∀ i, i < cs.length → (view xs i).1 ≤ limit) ∧ rs.map (view xs) = ys := by
  cases e : Frames.read mode crc w z raw with
  | none => simp [certified,e]
  | some q =>
    obtain ⟨rs,cs⟩ := q
    by_cases h : Consistent hash cs xs
    · simp [certified,e,verifyIff,h,accepted h,and_assoc]
    simp [certified,e,verifyIff,h]

theorem unambiguous {mode : Frames.Kind} {crc : Bool} {raw : List Nat} {w z limit : Nat}
    {a b : List Observation}
    (l : certified hash mode crc w z limit xs raw = some a)
    (r : certified hash mode crc w z limit ys raw = some b) : xs = ys ∧ a = b := by
  obtain ⟨rs,cs,e,h,_,v,_⟩ := certifiedIff.mp l
  obtain ⟨ss,ds,f,k,_⟩ := certifiedIff.mp r
  rw [e] at f
  cases f
  obtain rfl := unique v h k
  rw [l] at r
  exact ⟨rfl,Option.some.inj r⟩

theorem malformed {mode : Frames.Kind} {crc : Bool} {raw : List Nat} {w z : Nat}
    (e : Frames.read mode crc w z raw = none) (hash : Hash) (limit : Nat)
    (xs : List Observation) : certified hash mode crc w z limit xs raw = none := by
  simp [certified,e]

theorem specialHeader (c : Record) (children : List Observation) (s : c.special = true)
    (a : c.odd = false) : reprBytes c children =
    [c.refs.length + 8, 2*c.payload.length] ++ c.payload ++
    children.flatMap Special.depthBytes ++ children.flatMap Prod.snd := by
  simp [reprBytes,s,a]

theorem specialPair (c : Record) (x y : Observation) (s : c.special = true)
    (a : c.odd = false) (r : c.refs.length = 2) : reprBytes c [x,y] =
    [10,2*c.payload.length] ++ c.payload ++ Special.depthBytes x ++ Special.depthBytes y ++
    x.2 ++ y.2 := by
  rw [specialHeader _ _ s a]
  simp [r,List.append_assoc]

end Cells.Admit

#print axioms Cells.Admit.plainRows
#print axioms Cells.Admit.listed
#print axioms Cells.Admit.forward
#print axioms Cells.Admit.arcs
#print axioms Cells.Admit.scan
#print axioms Cells.Admit.suffix
#print axioms Cells.Admit.scans
#print axioms Cells.Admit.deterministic
#print axioms Cells.Admit.noLinks
#print axioms Cells.Admit.agreed
#print axioms Cells.Admit.ordinary
#print axioms Cells.Admit.lookup
#print axioms Cells.Admit.child
#print axioms Cells.Admit.uniqueAt
#print axioms Cells.Admit.unique
#print axioms Cells.Admit.depth
#print axioms Cells.Admit.bounded
#print axioms Cells.Admit.structural
#print axioms Cells.Admit.accepted
#print axioms Cells.Admit.proofAt
#print axioms Cells.Admit.updateAt
#print axioms Cells.Admit.roundTrip
#print axioms Cells.Admit.complete
#print axioms Cells.Admit.traceRow
#print axioms Cells.Admit.projected
#print axioms Cells.Admit.fixed
#print axioms Cells.Admit.observed
#print axioms Cells.Admit.uniqueTranscript
#print axioms Cells.Admit.overLimit
#print axioms Cells.Admit.monotone
#print axioms Cells.Admit.rootOrder
#print axioms Cells.Admit.goodIff
#print axioms Cells.Admit.verifyIff
#print axioms Cells.Admit.certifiedIff
#print axioms Cells.Admit.unambiguous
#print axioms Cells.Admit.malformed
#print axioms Cells.Admit.specialHeader
#print axioms Cells.Admit.specialPair


namespace Cells.Derived
open Roots Visit Admit

-- Reverse traversal stores only the suffix of already computed observations.
-- Edges in the decoded table still use absolute, zero-based row numbers.
def step (hash : Hash) (base : Nat) (tail : List Observation) (c : Record) : Observation :=
  let children := c.refs.map (fun j => view tail (j - base))
  (height children, hash (reprBytes c children))

def build (hash : Hash) : Nat → List Record → List Observation
  | _, [] => []
  | i, c::cs =>
    let tail := build hash (i+1) cs
    step hash (i+1) tail c :: tail

variable {cs : List Record} {c : Record} {i j : Nat} {rs : List Nat}
  {xs ys : List Observation} {hash : Hash}

theorem size (hash : Hash) (i : Nat) (cs : List Record) :
    (build hash i cs).length = cs.length := by
  induction cs generalizing i <;> simp [build, *]

theorem remaining (hash : Hash) (cs : List Record) (base n : Nat) :
    (build hash base cs).drop n = build hash (base+n) (cs.drop n) := by
  induction n generalizing cs base with
  | zero => simp
  | succ n ih =>
    cases cs with
    | nil => simp [build]
    | cons c cs =>
      simp only [build,List.drop_succ_cons,ih]
      rw [show base+1+n = base+(n+1) by omega]

theorem select (xs : List Observation) (base j : Nat) (h : base ≤ j) :
    view (xs.drop base) (j-base) = view xs j := by
  simp [view,List.getElem?_drop,Nat.add_sub_of_le h]

theorem headRow (hash : Hash) (e : cs[i]? = some c) :
    view (build hash 0 cs) i = step hash (i+1) ((build hash 0 cs).drop (i+1)) c := by
  rw [←select (build hash 0 cs) i i (by omega),remaining,remaining]
  simp only [Nat.zero_add,Nat.sub_self]
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp e).choose]
  obtain ⟨b,h⟩ := List.getElem?_eq_some_iff.mp e
  simp [view,build,h]

theorem row (hash : Hash) (v : Depth.Valid cs) (e : cs[i]? = some c) :
    view (build hash 0 cs) i = calculate hash (build hash 0 cs) c := by
  rw [headRow hash e]
  have eq : c.refs.map (fun j => view ((build hash 0 cs).drop (i+1)) (j-(i+1))) =
      kids (build hash 0 cs) c := by
    refine List.map_congr_left ?_
    intro j hj
    exact select _ _ _ (v _ (Depth.listed e) j hj).1
  simp only [step,calculate,eq]

theorem sameAt {i : Nat} (v : Depth.Valid cs) (h : Consistent hash cs xs) (a : i < cs.length) :
    view (build hash 0 cs) i = view xs i := by
  rw [row hash v (Visit.listed a),h.row i _ (Visit.listed a)]
  have eq : kids (build hash 0 cs) (cell cs i) = kids xs (cell cs i) := by
    refine List.map_congr_left ?_
    intro j hj
    obtain ⟨lt,b⟩ := Visit.forward v a hj
    exact sameAt v h b
  simp only [calculate,eq]
termination_by cs.length - i
decreasing_by omega

theorem matchesTable (v : Depth.Valid cs) (h : Consistent hash cs xs) :
    build hash 0 cs = xs := by
  apply List.ext_getElem?
  intro i
  by_cases b : i < cs.length
  · have eq := sameAt v h b
    have a : i < (build hash 0 cs).length := by rw [size];exact b
    rw [lookup h b,←eq]
    simp [view,a]
  rw [List.getElem?_eq_none_iff.mpr (by rw [size];omega),
    List.getElem?_eq_none_iff.mpr (by rw [h.size];omega)]

theorem atDepth {i : Nat} (hash : Hash) (v : Depth.Valid cs) (a : i < cs.length) :
    (view (build hash 0 cs) i).1 = Depth.depth (strip cs) (fun _ => []) i := by
  have e := Visit.listed a
  have all : (edges cs i).map (fun j => (view (build hash 0 cs) j).1 + 1) =
      (edges cs i).map (fun j => Depth.depth (strip cs) (fun _ => []) j + 1) := by
    refine List.map_congr_left ?_
    intro j hj
    obtain ⟨lt,b⟩ := Visit.forward v a hj
    rw [atDepth hash v b]
  rw [row hash v e,Depth.depth,Depth.valueEq (Admit.forward v) (plainRows cs) _ (Admit.listed e)]
  unfold edges Depth.depth at all
  simp only [calculate,height,kids,Admit.plain,combine,List.map_map,Function.comp_def,all]
termination_by cs.length - i
decreasing_by omega

theorem within (hash : Hash) (v : Depth.Valid cs) (limit : Nat) :
    Graph.suffixBound cs limit = true ↔
      ∀ i, i < cs.length → (view (build hash 0 cs) i).1 ≤ limit := by
  rw [←suffix,Graph.suffixIff (Admit.forward v) (plainRows cs) (fun _ => []),
    show (strip cs).length = cs.length by simp [strip]]
  exact forall_congr' fun _ => forall_congr' fun a => by rw [atDepth hash v a]

def Digest (hash : Hash) := ∀ bs, (hash bs).length = 32 ∧ Inverse.Bytes (hash bs)

theorem fits (digest : Digest hash) (v : Depth.Valid cs) (bound : Graph.suffixBound cs 65535) :
    Consistent hash cs (build hash 0 cs) := by
  refine ⟨size hash 0 cs,?_,fun _ _ e => row hash v e⟩
  intro x hx
  obtain ⟨i,a,h⟩ := List.mem_iff_getElem.mp hx
  have b : i < cs.length := by rwa [size] at a
  have e : view (build hash 0 cs) i = x := by simp [view,a,h]
  rw [←e]
  refine ⟨Nat.lt_succ_of_le ((within hash v 65535).mp bound i b),?_⟩
  rw [row hash v (Visit.listed b)]
  exact digest _

theorem necessary (v : Depth.Valid cs) (h : Consistent hash cs xs) :
    Graph.suffixBound cs 65535 := by
  apply (bounded v h 65535).mpr
  intro i hi
  exact Nat.le_of_lt_succ (h.valid _ (List.mem_of_getElem? (lookup h hi))).1

theorem existsIff (digest : Digest hash) (v : Depth.Valid cs) :
    (∃ xs, Consistent hash cs xs) ↔ Graph.suffixBound cs 65535 := by
  exact ⟨fun ⟨_,h⟩ => necessary v h,fun b => ⟨_,fits digest v b⟩⟩

def admit (hash : Hash) (rs : List Nat) (cs : List Record) (limit : Nat) :=
  let xs := build hash 0 cs
  if xs.all Admit.good && allowed rs cs xs limit then some (rs.map (view xs)) else none

theorem irregular (hash : Hash) (v : ¬ Depth.Valid cs) (rs : List Nat) (limit : Nat) :
    admit hash rs cs limit = none := by
  simp [admit,allowed,noLinks v]

theorem checked (hash : Hash) (rs : List Nat) (cs : List Record) (limit : Nat) :
    admit hash rs cs limit =
      let xs := build hash 0 cs
      if verify hash cs xs && allowed rs cs xs limit then some (rs.map (view xs)) else none := by
  by_cases v : Depth.Valid cs
  · have eq : (build hash 0 cs).all Admit.good = verify hash cs (build hash 0 cs) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,goodIff,verifyIff]
      exact ⟨fun g => ⟨size hash 0 cs,g,fun _ _ e => row hash v e⟩,fun h => h.valid⟩
    simp [admit,eq]
  simp [irregular hash v,allowed,noLinks v]

def decode (hash : Hash) (mode : Frames.Kind) (crc : Bool) (w z limit : Nat)
    (raw : List Nat) := do
  let (rs,cs) ← Frames.read mode crc w z raw
  admit hash rs cs limit

variable {mode : Frames.Kind} {crc : Bool} {w z limit : Nat} {raw : List Nat}

theorem decoded (hash : Hash) (e : Frames.read mode crc w z raw = some (rs,cs)) :
    decode hash mode crc w z limit raw =
      certified hash mode crc w z limit (build hash 0 cs) raw := by
  simp only [decode,certified,e,checked]
  rfl

theorem recover (h : certified hash mode crc w z limit xs raw = some ys) :
    decode hash mode crc w z limit raw = some ys := by
  obtain ⟨rs,cs,e,k,_,v,_⟩ := certifiedIff.mp h
  rw [decoded hash e,matchesTable v k,h]

theorem witness (h : decode hash mode crc w z limit raw = some ys) :
    ∃ xs, certified hash mode crc w z limit xs raw = some ys := by
  cases e : Frames.read mode crc w z raw with
  | none => simp [decode,e] at h
  | some q =>
    obtain ⟨rs,cs⟩ := q
    exact ⟨_,(decoded hash e).symm.trans h⟩

theorem equivalence :
    decode hash mode crc w z limit raw = some ys ↔
      ∃ xs, certified hash mode crc w z limit xs raw = some ys :=
  ⟨witness,fun ⟨_,h⟩ => recover h⟩

theorem refused :
    decode hash mode crc w z limit raw = none ↔
      ∀ xs, certified hash mode crc w z limit xs raw = none := by
  constructor
  · intro no xs
    cases e : certified hash mode crc w z limit xs raw with
    | none => rfl
    | some ys => rw [recover e] at no; contradiction
  intro all
  cases e : decode hash mode crc w z limit raw with
  | none => rfl
  | some ys =>
    obtain ⟨xs,h⟩ := witness e
    rw [all xs] at h
    contradiction

theorem badFrame (hash : Hash) (e : Frames.read mode crc w z raw = none) :
    decode hash mode crc w z limit raw = none := by simp [decode,e]

theorem badLinks (hash : Hash) (e : Frames.read mode crc w z raw = some (rs,cs))
    (v : ¬ Depth.Valid cs) : decode hash mode crc w z limit raw = none := by
  simp [decode,e,irregular hash v]

theorem result (hash : Hash) (e : Frames.read mode crc w z raw = some (rs,cs)) :
    decode hash mode crc w z limit raw = some ys ↔
      Consistent hash cs (build hash 0 cs) ∧ (rs ≠ [] ∧ Visit.starts cs rs) ∧
      Depth.Valid cs ∧ (∀ c ∈ cs, Special.judge (build hash 0 cs) c = true ∧ Graph.complete c = true) ∧
      (∀ i, i < cs.length → (view (build hash 0 cs) i).1 ≤ limit) ∧
      rs.map (view (build hash 0 cs)) = ys := by
  rw [decoded hash e,certifiedIff]
  constructor
  · rintro ⟨a,b,f,p⟩
    rw [e] at f
    cases f
    exact p
  exact fun h => ⟨rs,cs,e,h⟩

theorem written (hash : Hash) (fit : Frames.fits mode w z rs cs) :
    decode hash mode crc w z limit (Frames.write mode crc w z rs cs) =
      admit hash rs cs limit := by simp [decode,Frames.reads fit crc]

theorem roundTrip (fit : Frames.fits mode w z rs cs) (h : Consistent hash cs xs)
    (ok : allowed rs cs xs limit = true) :
    decode hash mode crc w z limit (Frames.write mode crc w z rs cs) =
      some (rs.map (view xs)) := by
  apply recover (xs := xs)
  simp [certified,Frames.reads fit crc,verifyIff.mpr h,ok]

theorem exact (digest : Digest hash) (e : Frames.read mode crc w z raw = some (rs,cs))
    (small : limit < 65536) :
    decode hash mode crc w z limit raw = some ys ↔
      (rs ≠ [] ∧ Visit.starts cs rs) ∧ Depth.Valid cs ∧
      (∀ c ∈ cs, Special.judge (build hash 0 cs) c = true ∧ Graph.complete c = true) ∧
      Graph.suffixBound cs limit = true ∧ rs.map (view (build hash 0 cs)) = ys := by
  rw [result hash e]
  constructor
  · exact fun ⟨_,r,v,k,b,t⟩ => ⟨r,v,k,(within hash v limit).mpr b,t⟩
  rintro ⟨r,v,k,b,t⟩
  have a := (within hash v limit).mp b
  refine ⟨fits digest v ((within hash v 65535).mpr ?_),r,v,k,a,t⟩
  exact fun i h => Nat.le_trans (a i h) (Nat.le_of_lt_succ small)

theorem excessive (hash : Hash) (e : Frames.read mode crc w z raw = some (rs,cs))
    (bad : Graph.suffixBound cs limit = false) :
    decode hash mode crc w z limit raw = none := by
  cases h : decode hash mode crc w z limit raw with
  | none => rfl
  | some ys =>
    obtain ⟨_,_,v,_,b,_⟩ := (result hash e).mp h
    rw [(within hash v limit).mpr b] at bad
    contradiction

theorem stable (h : decode hash mode crc w z limit raw = some ys)
    (e : Frames.read mode crc w z raw = some (rs,cs))
    (fit : Frames.fits mode' w' z' rs cs) (crc' : Bool) :
    decode hash mode' crc' w' z' limit (Frames.write mode' crc' w' z' rs cs) = some ys := by
  rw [written hash fit]
  simpa [decode,e] using h

-- Only the representations encountered in the original traversal matter.
def Agrees (a b : Hash) (cs : List Record) :=
  ∀ p ∈ trace cs (build a 0 cs), a p.2 = b p.2

theorem congruent (v : Depth.Valid cs) (h : Consistent hash cs xs)
    (eq : Agrees hash other cs) : Consistent other cs xs := by
  unfold Agrees at eq
  rw [matchesTable v h] at eq
  apply observed h.valid
  have same : evaluate other cs xs = evaluate hash cs xs := by
    refine List.map_congr_left ?_
    intro p hp
    exact congrArg (Prod.mk p.1) (eq p hp).symm
  rw [same,fixed h]

theorem sameTable (v : Depth.Valid cs) (h : Consistent hash cs xs)
    (eq : Agrees hash other cs) : build other 0 cs = build hash 0 cs := by
  rw [matchesTable v (congruent v h eq),matchesTable v h]

theorem sameDecode (h : decode hash mode crc w z limit raw = some ys)
    (e : Frames.read mode crc w z raw = some (rs,cs))
    (eq : Agrees hash other cs) : decode other mode crc w z limit raw = some ys := by
  obtain ⟨k,_,v,_⟩ := (result hash e).mp h
  simp [decode,e,admit,sameTable v k eq] at *
  exact h

theorem sameRejection (digest : Digest hash) (v : Depth.Valid cs)
    (bound : Graph.suffixBound cs 65535)
    (e : Frames.read mode crc w z raw = some (rs,cs)) (eq : Agrees hash other cs) :
    decode other mode crc w z limit raw = decode hash mode crc w z limit raw := by
  simp [decode,e]
  unfold admit
  rw [sameTable v (fits digest v bound) eq]

theorem wireIff (digest : Digest hash) (bytes : Inverse.Bytes raw)
    (widths : Inverse.Widths w z) (small : limit < 65536) :
    decode hash mode crc w z limit raw = some ys ↔
      ∃ rs cs, Frames.fits mode w z rs cs ∧ Frames.write mode crc w z rs cs = raw ∧
      (rs ≠ [] ∧ Visit.starts cs rs) ∧ Depth.Valid cs ∧
      (∀ c ∈ cs, Special.judge (build hash 0 cs) c = true ∧ Graph.complete c = true) ∧
      Graph.suffixBound cs limit = true ∧ rs.map (view (build hash 0 cs)) = ys := by
  constructor
  · intro ok
    cases e : Frames.read mode crc w z raw with
    | none => rw [badFrame hash e] at ok; contradiction
    | some q =>
      obtain ⟨rs,cs⟩ := q
      obtain ⟨fit,encoded⟩ := (Frames.readIff bytes widths).mp e
      exact ⟨rs,cs,fit,encoded,(exact digest e small).mp ok⟩
  rintro ⟨rs,cs,fit,encoded,h⟩
  exact (exact digest ((Frames.readIff bytes widths).mpr ⟨fit,encoded⟩) small).mpr h

theorem found (h : decode hash mode crc w z limit raw = some ys)
    (e : Frames.read mode crc w z raw = some (rs,cs)) (a : cs[i]? = some c) :
    (hash (reprBytes c (kids (build hash 0 cs) c))).length = 32 := by
  have k := ((result hash e).mp h).1
  have b := (List.getElem?_eq_some_iff.mp a).choose
  have ok := k.valid _ (List.mem_of_getElem? (lookup k b))
  rw [k.row _ _ a] at ok
  exact ok.2.1

theorem missing (e : Frames.read mode crc w z raw = some (rs,cs)) (a : cs[i]? = some c)
    (bad : hash (reprBytes c (kids (build hash 0 cs) c)) = []) :
    decode hash mode crc w z limit raw = none := by
  cases ok : decode hash mode crc w z limit raw with
  | none => rfl
  | some ys =>
    have h := found ok e a
    simp [bad] at h

end Cells.Derived

#print axioms Cells.Derived.size
#print axioms Cells.Derived.remaining
#print axioms Cells.Derived.select
#print axioms Cells.Derived.headRow
#print axioms Cells.Derived.row
#print axioms Cells.Derived.sameAt
#print axioms Cells.Derived.matchesTable
#print axioms Cells.Derived.atDepth
#print axioms Cells.Derived.within
#print axioms Cells.Derived.fits
#print axioms Cells.Derived.necessary
#print axioms Cells.Derived.existsIff
#print axioms Cells.Derived.irregular
#print axioms Cells.Derived.checked
#print axioms Cells.Derived.decoded
#print axioms Cells.Derived.recover
#print axioms Cells.Derived.witness
#print axioms Cells.Derived.equivalence
#print axioms Cells.Derived.refused
#print axioms Cells.Derived.badFrame
#print axioms Cells.Derived.badLinks
#print axioms Cells.Derived.result
#print axioms Cells.Derived.written
#print axioms Cells.Derived.roundTrip
#print axioms Cells.Derived.exact
#print axioms Cells.Derived.excessive
#print axioms Cells.Derived.stable
#print axioms Cells.Derived.congruent
#print axioms Cells.Derived.sameTable
#print axioms Cells.Derived.sameDecode
#print axioms Cells.Derived.sameRejection
#print axioms Cells.Derived.wireIff
#print axioms Cells.Derived.found
#print axioms Cells.Derived.missing


namespace Cells.Mixed
open Roots (Hash Observation)
open Visit Forest Admit

variable {cs ds : List Record} {rs ss : List Nat} {i j : Nat} {hash : Hash}
  {xs ys : List Observation} {c d : Record}

def obs (hash : Hash) (cs : List Record) := Derived.build hash 0 cs
def atRow (hash : Hash) (cs : List Record) := view (obs hash cs)

theorem lift {α : Type} {f g : Nat → α} (eq : roots cs rs = roots ds ss)
    (h : ∀ x ∈ rs, ∀ y ∈ ss, term cs x = term ds y → f x = g y) :
    rs.map f = ss.map g := by
  induction rs generalizing ss with
  | nil => simpa [roots] using eq
  | cons x rs ih =>
    cases ss with
    | nil => simp [roots] at eq
    | cons y ss =>
      simp only [roots,List.map_cons,List.cons.injEq] at eq
      rw [List.map_cons,List.map_cons,h x (by simp) y (by simp) eq.1]
      exact congrArg (List.cons _) (ih eq.2
        (fun i a j b => h i (by simp [a]) j (by simp [b])))

theorem arity (eq : roots cs rs = roots ds ss) : rs.length = ss.length := by
  simpa [roots] using congrArg List.length eq

theorem sameRow {i j : Nat} (hash : Hash) (v : Depth.Valid cs) (w : Depth.Valid ds)
    (a : i < cs.length) (b : j < ds.length) (eq : term cs i = term ds j) :
    atRow hash cs i = atRow hash ds j := by
  obtain ⟨s,o,p,r⟩ := parts v w a b eq
  have m := arity r
  have k : kids (obs hash cs) (cell cs i) = kids (obs hash ds) (cell ds j) := by
    apply lift r
    intro x ax y by' e
    obtain ⟨lt,hx⟩ := Visit.forward v a ax
    have hy := (Visit.forward w b by').2
    exact sameRow hash v w hx hy e
  unfold atRow obs
  rw [Derived.row hash v (Visit.listed a),Derived.row hash w (Visit.listed b)]
  unfold obs at k
  unfold edges at m
  simp only [calculate,k,reprBytes,s,o,p,m]
termination_by cs.length - i
decreasing_by omega

theorem sameRoots (hash : Hash) (v : Depth.Valid cs) (w : Depth.Valid ds)
    (r : starts cs rs) (s : starts ds ss) (eq : roots cs rs = roots ds ss) :
    rs.map (atRow hash cs) = ss.map (atRow hash ds) := by
  exact lift eq (fun i a j b => sameRow hash v w (r i a) (s j b))

theorem sameKids (hash : Hash) (v : Depth.Valid cs) (w : Depth.Valid ds)
    (a : i < cs.length) (b : j < ds.length) (eq : term cs i = term ds j) :
    kids (obs hash cs) (cell cs i) = kids (obs hash ds) (cell ds j) := by
  apply sameRoots hash v w _ _ (parts v w a b eq).2.2.2
  · exact fun _ h => (Visit.forward v a h).2
  exact fun _ h => (Visit.forward w b h).2

theorem inputs (hash : Hash) (v : Depth.Valid cs) (w : Depth.Valid ds)
    (a : i < cs.length) (b : j < ds.length) (eq : term cs i = term ds j) :
    (trace cs (obs hash cs))[i]? = (trace ds (obs hash ds))[j]? := by
  obtain ⟨s,o,p,r⟩ := parts v w a b eq
  have m := arity r
  unfold edges at m
  rw [traceRow _ (Visit.listed a),traceRow _ (Visit.listed b),sameKids hash v w a b eq]
  simp only [reprBytes,s,o,p,m]

def field (c : Record) (j : Nat) (x : Observation) :=
  (c.payload.drop (1+32*j)).take 32 = x.2 ∧
  (c.payload.drop (1+32*c.refs.length+2*j)).take 2 = Special.depthBytes x

theorem fields (h : Special.valid xs) (b : ∀ i ∈ c.refs, i < xs.length) :
    childrenMatch (Special.table xs) c = true ↔
      c.special = false ∨ ∀ j x, (kids xs c)[j]? = some x → field c j x := by
  simp only [childrenMatch,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true]
  apply or_congr_right
  constructor
  · intro ok j x a
    rw [kids,List.getElem?_map] at a
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp a
    have got : xs[i]? = some (view xs i) := by simp [view,b i (List.mem_of_getElem? hi)]
    exact (Special.child h got c j).mp (ok (i,j) (List.mem_zipIdx_iff_getElem?.mpr hi))
  intro ok
  rintro ⟨i,j⟩ hi
  have a : c.refs[j]? = some i := List.mem_zipIdx_iff_getElem?.mp hi
  have got : xs[i]? = some (view xs i) := by simp [view,b i (List.mem_of_getElem? a)]
  exact (Special.child h got c j).mpr (ok j _ (by simp [kids,a]))

theorem judge (h : Special.valid xs) (k : Special.valid ys)
    (a : ∀ i ∈ c.refs, i < xs.length) (b : ∀ j ∈ d.refs, j < ys.length)
    (s : c.special = d.special) (o : c.odd = d.odd) (p : c.payload = d.payload)
    (eq : kids xs c = kids ys d) :
    Special.judge xs c = Special.judge ys d := by
  have m : c.refs.length = d.refs.length := by simpa [kids] using congrArg List.length eq
  apply Bool.eq_iff_iff.mpr
  rw [Special.judge,Special.judge,Bool.and_eq_true,Bool.and_eq_true,fields h a,fields k b]
  simp only [Record.layout,s,o,p,m,field,eq]

-- Directional coverage permits dropping unreachable rows, not silently
-- adding arbitrary rows that might fail the whole-table checks.
def Covers (cs ds : List Record) :=
  ∀ j, j < ds.length → ∃ i, i < cs.length ∧ term cs i = term ds j

def Live (cs : List Record) (rs : List Nat) := ∀ i, i < cs.length → Reindex.Reach cs rs i

theorem coverage (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs)
    (s : starts ds ss) (eq : roots cs rs = roots ds ss) (live : Live ds ss) :
    Covers cs ds := by
  intro j b
  obtain ⟨i,h,e⟩ := partner w v s r eq.symm (live j b)
  exact ⟨i,reachBound v r h,e.symm⟩

theorem trans {es : List Record} (a : Covers cs ds) (b : Covers ds es) : Covers cs es := by
  intro k hk
  obtain ⟨j,hj,y⟩ := b k hk
  obtain ⟨i,hi,x⟩ := a j hj
  exact ⟨i,hi,x.trans y⟩

theorem sizes (v : Depth.Valid cs) (w : Depth.Valid ds) (cov : Covers cs ds)
    (h : Consistent hash cs (obs hash cs)) : Consistent hash ds (obs hash ds) := by
  refine ⟨Derived.size hash 0 ds,?_,fun _ _ e => Derived.row hash w e⟩
  intro x hx
  obtain ⟨j,a,b⟩ := List.mem_iff_getElem.mp hx
  have lt : j < ds.length := by simpa [obs,Derived.size] using a
  obtain ⟨i,hi,e⟩ := cov j lt
  have t := h.valid _ (List.mem_of_getElem? (Admit.lookup h hi))
  have y : atRow hash ds j = x := by simp [atRow,view,a,b]
  rwa [←y,←sameRow hash v w hi lt e]

theorem judgments (v : Depth.Valid cs) (w : Depth.Valid ds)
    (h : Consistent hash cs (obs hash cs)) (k : Consistent hash ds (obs hash ds))
    (a : i < cs.length) (b : j < ds.length) (eq : term cs i = term ds j) :
    Special.judge (obs hash cs) (cell cs i) = Special.judge (obs hash ds) (cell ds j) ∧
    Graph.complete (cell cs i) = Graph.complete (cell ds j) := by
  obtain ⟨s,o,p,_⟩ := parts v w a b eq
  refine ⟨judge h.valid k.valid ?_ ?_ s o p (sameKids hash v w a b eq),?_⟩
  · rw [h.size];exact fun _ x => (Visit.forward v a x).2
  · rw [k.size];exact fun _ x => (Visit.forward w b x).2
  simp [Graph.complete,o,p]

theorem rows (v : Depth.Valid cs) (w : Depth.Valid ds) (cov : Covers cs ds)
    (h : Consistent hash cs (obs hash cs)) (k : Consistent hash ds (obs hash ds))
    (ok : ∀ c ∈ cs, Special.judge (obs hash cs) c = true ∧ Graph.complete c = true) :
    ∀ d ∈ ds, Special.judge (obs hash ds) d = true ∧ Graph.complete d = true := by
  intro d hd
  obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨i,a,eq⟩ := cov _ b
  obtain ⟨x,y⟩ := judgments v w h k a b eq
  have z := ok _ (List.mem_of_getElem? (Visit.listed a))
  rw [x,y] at z
  simpa [cell,b] using z

variable {m n : Frames.Kind} {a b : Bool} {u l p q limit : Nat} {left right : List Nat}

theorem depths (hash : Hash) (v : Depth.Valid cs) (w : Depth.Valid ds) (cov : Covers cs ds)
    (bound : ∀ i, i < cs.length → (atRow hash cs i).1 ≤ limit) :
    ∀ j, j < ds.length → (atRow hash ds j).1 ≤ limit := by
  intro j hj
  obtain ⟨i,hi,e⟩ := cov _ hj
  rw [←sameRow hash v w hi hj e]
  exact bound i hi

theorem transfer (src : Frames.read m a u l left = some (rs,cs))
    (dst : Frames.read n b p q right = some (ss,ds))
    (w : Depth.Valid ds) (s : starts ds ss) (eq : roots cs rs = roots ds ss)
    (cov : Covers cs ds) (ok : Derived.decode hash m a u l limit left = some ys) :
    Derived.decode hash n b p q limit right = some ys := by
  obtain ⟨h,⟨ne,r⟩,v,checks,bound,out⟩ := (Derived.result hash src).mp ok
  apply (Derived.result hash dst).mpr
  have k := sizes v w cov h
  have count := arity eq
  have positive : ss ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [←count]
    exact List.length_pos_iff.mpr ne
  exact ⟨k,⟨positive,s⟩,w,rows v w cov h k checks,depths hash v w cov bound,
    (sameRoots hash v w r s eq).symm.trans out⟩

theorem compact (src : Frames.read m a u l left = some (rs,cs))
    (dst : Frames.read n b p q right = some (ss,ds))
    (w : Depth.Valid ds) (s : starts ds ss) (eq : roots cs rs = roots ds ss)
    (live : Live ds ss) (ok : Derived.decode hash m a u l limit left = some ys) :
    Derived.decode hash n b p q limit right = some ys := by
  obtain ⟨_,⟨_,r⟩,v,_⟩ := (Derived.result hash src).mp ok
  exact transfer src dst w s eq (coverage v w r s eq live) ok

theorem identical (hash : Hash) (limit : Nat) (src : Frames.read m a u l left = some (rs,cs))
    (dst : Frames.read n b p q right = some (ss,ds))
    (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs) (s : starts ds ss)
    (eq : roots cs rs = roots ds ss) (x : Covers cs ds) (y : Covers ds cs) :
    Derived.decode hash m a u l limit left = Derived.decode hash n b p q limit right := by
  cases e : Derived.decode hash m a u l limit left with
  | some ys => exact (transfer src dst w s eq x e).symm
  | none =>
    cases f : Derived.decode hash n b p q limit right with
    | none => rfl
    | some ys => rw [transfer dst src v r eq.symm y f] at e;contradiction

theorem sharing (hash : Hash) (limit : Nat)
    (src : Frames.read m a u l left = some (rs,cs))
    (dst : Frames.read n b p q right = some (ss,ds))
    (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs) (s : starts ds ss)
    (eq : roots cs rs = roots ds ss) (x : Live cs rs) (y : Live ds ss) :
    Derived.decode hash m a u l limit left = Derived.decode hash n b p q limit right :=
  identical hash limit src dst v w r s eq (coverage v w r s eq y) (coverage w v s r eq.symm x)

theorem emitted (hash : Hash) (limit : Nat) (a b : Bool)
    (src : Frames.fits m u l rs cs) (dst : Frames.fits n p q ss ds)
    (v : Depth.Valid cs) (w : Depth.Valid ds) (r : starts cs rs) (s : starts ds ss)
    (eq : roots cs rs = roots ds ss) (x : Live cs rs) (y : Live ds ss) :
    Derived.decode hash m a u l limit (Frames.write m a u l rs cs) =
      Derived.decode hash n b p q limit (Frames.write n b p q ss ds) :=
  sharing hash limit (Frames.reads src a) (Frames.reads dst b) v w r s eq x y


-- The decision procedure expands trees. It is used only for small replay
-- inputs. The transfer theorems above have no size or sharing bound.
def links (cs : List Record) := cs.zipIdx.all fun (c,i) =>
  c.refs.all (fun j => decide (i < j ∧ j < cs.length))

def included (cs ds : List Record) :=
  (directory ds).all (fun t => (directory cs).contains t)

def compatible (cs ds : List Record) (rs ss : List Nat) :=
  links cs && links ds && Graph.rooted rs cs && Graph.rooted ss ds &&
    roots cs rs == roots ds ss && included cs ds && included ds cs

theorem valid : links cs = true ↔ Depth.Valid cs := by
  simp [links,Depth.Valid,List.all_eq_true]

theorem present {t : Tree} : t ∈ directory cs ↔ ∃ i, i < cs.length ∧ term cs i = t := by
  simp [directory,roots]

theorem covered : included cs ds = true ↔ Covers cs ds := by
  simp only [included,List.all_eq_true,List.contains_iff_mem,present]
  constructor
  · exact fun h j b => h _ ⟨j,b,rfl⟩
  intro h t m
  obtain ⟨j,b,rfl⟩ := m
  exact h j b

theorem compatibleIff :
    compatible cs ds rs ss = true ↔ Depth.Valid cs ∧ Depth.Valid ds ∧
      (rs ≠ [] ∧ starts cs rs) ∧ (ss ≠ [] ∧ starts ds ss) ∧
      roots cs rs = roots ds ss ∧ Covers cs ds ∧ Covers ds cs := by
  simp only [compatible,Bool.and_eq_true,valid,Graph.rootedIff,starts,covered,beq_iff_eq,and_assoc]

theorem automatic (hash : Hash) (limit : Nat)
    (src : Frames.read m a u l left = some (rs,cs))
    (dst : Frames.read n b p q right = some (ss,ds))
    (ok : compatible cs ds rs ss = true) :
    Derived.decode hash m a u l limit left = Derived.decode hash n b p q limit right := by
  obtain ⟨v,w,⟨_,r⟩,⟨_,s⟩,eq,x,y⟩ := compatibleIff.mp ok
  exact identical hash limit src dst v w r s eq x y

theorem complete (v : Depth.Valid cs) (w : Depth.Valid ds)
    (r : starts cs rs) (s : starts ds ss) (x : Live cs rs) (y : Live ds ss)
    (ne : rs ≠ []) (ns : ss ≠ []) :
    compatible cs ds rs ss = true ↔ roots cs rs = roots ds ss := by
  rw [compatibleIff]
  exact ⟨fun h => h.2.2.2.2.1,fun h => ⟨v,w,⟨ne,r⟩,⟨ns,s⟩,h,
    coverage v w r s h y,coverage w v s r h.symm x⟩⟩

theorem reverse (ok : compatible cs ds rs ss = true) : compatible ds cs ss rs = true := by
  obtain ⟨v,w,r,s,eq,x,y⟩ := compatibleIff.mp ok
  exact compatibleIff.mpr ⟨w,v,s,r,eq.symm,y,x⟩

theorem compose {es : List Record} {ts : List Nat} (x : compatible cs ds rs ss = true)
    (y : compatible ds es ss ts = true) : compatible cs es rs ts = true := by
  obtain ⟨v,_,r,_,e,h,h'⟩ := compatibleIff.mp x
  obtain ⟨_,w,_,s,f,k,k'⟩ := compatibleIff.mp y
  exact compatibleIff.mpr ⟨v,w,r,s,e.trans f,trans h k,trans k' h'⟩

-- Equality of ordered roots alone cannot transfer a refusal when
-- unreferenced rows are admitted into the input domain.
private def leaf : Record := ⟨false,false,[],[]⟩
private def invalid : Record := ⟨true,false,[0],[]⟩
private def fixture : Hash := fun _ => List.replicate 32 0

theorem extraRow :
    roots [leaf] [0] = roots [leaf,invalid] [0] ∧
    Derived.admit fixture [0] [leaf] 1024 = some [(0,List.replicate 32 0)] ∧
    Derived.admit fixture [0] [leaf,invalid] 1024 = none := by
  decide

end Cells.Mixed

#print axioms Cells.Mixed.lift
#print axioms Cells.Mixed.arity
#print axioms Cells.Mixed.sameRow
#print axioms Cells.Mixed.sameRoots
#print axioms Cells.Mixed.sameKids
#print axioms Cells.Mixed.inputs
#print axioms Cells.Mixed.fields
#print axioms Cells.Mixed.judge
#print axioms Cells.Mixed.coverage
#print axioms Cells.Mixed.trans
#print axioms Cells.Mixed.sizes
#print axioms Cells.Mixed.judgments
#print axioms Cells.Mixed.rows
#print axioms Cells.Mixed.depths
#print axioms Cells.Mixed.transfer
#print axioms Cells.Mixed.compact
#print axioms Cells.Mixed.identical
#print axioms Cells.Mixed.sharing
#print axioms Cells.Mixed.emitted
#print axioms Cells.Mixed.valid
#print axioms Cells.Mixed.present
#print axioms Cells.Mixed.covered
#print axioms Cells.Mixed.compatibleIff
#print axioms Cells.Mixed.automatic
#print axioms Cells.Mixed.complete
#print axioms Cells.Mixed.reverse
#print axioms Cells.Mixed.compose
#print axioms Cells.Mixed.extraRow


namespace Cells.Index
open Visit Reindex Import

variable {cs : List Record} {rs xs : List Nat} {i j : Nat}

theorem own (a : i < cs.length) : row cs id i = cs[i] := by
  simp [row,changeRefs,cell,a]

theorem noneLater (nd : cs.Nodup) (a : i < cs.length) (b : j < cs.length) :
    matchesLater cs id i j = false := by
  rw [matchesLater,own a,own b]
  simp only [decide_eq_false_iff_not]
  rintro ⟨lt,eq⟩
  have same := congrArg cs.idxOf eq
  rw [nd.idxOf_getElem _ a,nd.idxOf_getElem _ b] at same
  omega

theorem keep (nd : cs.Nodup) (a : i < cs.length) : pick cs id i = i := by
  have e : (List.range cs.length).find? (matchesLater cs id i) = none := by
    apply List.find?_eq_none.mpr
    exact fun _ h => by simp [noneLater nd a (List.mem_range.mp h)]
  simp [pick,e]

theorem singleton (nd : cs.Nodup) (a : i < cs.length) : assignKey cs i id = id := by
  funext x
  simp [assignKey,Weight.put,keep nd a]
  exact Eq.symm

theorem fold (nd : cs.Nodup) (b : ∀ i ∈ xs, i < cs.length) :
    xs.foldr (assignKey cs) id = id := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldr_cons,ih (fun x hx => b x (by simp [hx])),singleton nd (b i (by simp))]

theorem identity (nd : cs.Nodup) : keys cs = id := by
  rw [keys,Weight.rightEq,Weight.readCache]
  exact fold nd fun _ h => List.mem_range.mp h

theorem allKept (nd : cs.Nodup) : kept cs = List.range cs.length := by
  simp [kept,identity nd]

theorem position (nd : cs.Nodup) (a : i < cs.length) : slot (table cs) i = i := by
  rw [(entry a).2,index,allKept nd,identity nd]
  exact (Fixed.indexed (n := cs.length) (f := id) (by simp) (List.mem_range.mpr a)).symm

theorem moved (v : Depth.Valid cs) (nd : cs.Nodup) (a : i < cs.length) :
    move (table cs) (cell cs i) = cs[i] := by
  have e : (edges cs i).map (slot (table cs)) = (edges cs i).map id := by
    exact List.map_congr_left fun j hj => position nd (Visit.forward v a hj).2
  unfold edges at e
  rw [move,e]
  simpa [row,changeRefs] using own a

theorem noMerge (v : Depth.Valid cs) (nd : cs.Nodup) : compact cs = cs := by
  rw [compact,allKept nd]
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp [moved v nd hi]

theorem unchanged (v : Depth.Valid cs) (nd : cs.Nodup) (r : starts cs rs) :
    merge cs rs = (rs,cs) := by
  have e : rs.map (slot (table cs)) = rs.map id :=
    List.map_congr_left fun i a => position nd (r i a)
  simp [merge,noMerge v nd,e]

theorem bypass (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (nd : (post cs rs).2.Nodup) : load cs rs = post cs rs := by
  have h := postValid v p r ne
  exact unchanged h.dst nd (Graph.rootedIff.mp (Graph.targetRoots h)).2

def reduced (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :=
  let (ps,ds) := post cs rs
  if ds.Nodup then
    let (_,_,weights) := Weight.stages ds
    Visit.encode ds ps (fun i => weights i == 0) k crc
  else Fixed.fast cs rs k crc

theorem reducedEq (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) :
    reduced cs rs k crc = Import.encode cs rs k crc := by
  by_cases nd : (post cs rs).2.Nodup
  · simp only [reduced,ite_eq_left nd,Import.encode,bypass v p r ne nd,Weight.stagesEq]
    rfl
  simp [reduced,nd,Fixed.fastEq]

-- Materialize every weight update, keeping a total fallback function so
-- the equivalence also covers out-of-range reads in the reference model.
structure Store where
  values : Array Nat
  other : Weight.Weights

def empty (n : Nat) : Store := ⟨Array.replicate n 0, fun _ => 0⟩

def get (s : Store) (i : Nat) := match s.values[i]? with | some x => x | none => s.other i

def set (s : Store) (i x : Nat) : Store :=
  ⟨s.values.setIfInBounds i x,Weight.put s.other i x⟩

theorem init (n : Nat) : get (empty n) = (fun _ => 0) := by
  funext i
  by_cases h : i < n <;> simp [empty,get,h]

theorem update (s : Store) (i x : Nat) :
    get (set s i x) = Weight.put (get s) i x := by
  funext j
  by_cases e : j = i
  · subst j
    by_cases a : i < s.values.size <;> simp [get,set,Weight.put,Array.setIfInBounds,a]
  by_cases a : i < s.values.size <;>
    simp [get,set,Weight.put,Array.setIfInBounds,a,e,Ne.symm e]

def trim (d : Nat) : Store → Nat → List Nat → Store
  | s, _, [] => s
  | s, a, i::xs => trim d (set s i (min (get s i) (a/d))) (a+1) xs

theorem trimmed (d : Nat) (s : Store) (a : Nat) (xs : List Nat) :
    get (trim d s a xs) = Weight.trim d (get s) a xs := by
  induction xs generalizing s a with
  | nil => rfl
  | cons i xs ih => rw [trim,Weight.trim,ih,update]

def limit (s : Store) (xs : List Nat) :=
  let (cost,heavy) := Weight.partition (get s) xs.length 63 xs
  trim heavy.length s (63-cost) heavy

theorem limited (s : Store) (xs : List Nat) :
    get (limit s xs) = Weight.limit (get s) xs := by
  simp only [limit,Weight.limit,trimmed]

def first (cs : List Record) (i : Nat) (s : Store) :=
  set s i (min 255 (1 + Weight.total (get s) (edges cs i)))

def second (cs : List Record) (s : Store) (i : Nat) := limit s (edges cs i)

def third (cs : List Record) (i : Nat) (s : Store) :=
  let sum := 1 + Weight.total (get s) (edges cs i)
  set s i (if sum ≤ get s i then sum else 0)

theorem seeded (cs : List Record) (xs : List Nat) (s : Store) :
    get (xs.foldr (first cs) s) = xs.foldr (Weight.seed cs) (get s) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.foldr_cons,first,update,Weight.seed,ih]

theorem capped (cs : List Record) (xs : List Nat) (s : Store) :
    get (xs.foldl (second cs) s) = xs.foldl (Weight.restrict cs) (get s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => rw [List.foldl_cons,List.foldl_cons,ih,second,limited];rfl

theorem settled (cs : List Record) (xs : List Nat) (s : Store) :
    get (xs.foldr (third cs) s) = xs.foldr (Weight.settle cs) (get s) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.foldr_cons,third,update,Weight.settle,ih]

def assemble (cs : List Record) :=
  let indices := List.range cs.length
  let a := indices.foldr (first cs) (empty cs.length)
  let b := indices.foldl (second cs) a
  let c := indices.foldr (third cs) b
  c

def computed (cs : List Record) := fun i => get (assemble cs) i == 0

theorem weights (cs : List Record) : computed cs = Weight.labels cs := by
  unfold computed
  simp only [assemble,settled,capped,seeded,init]
  rfl

def encode (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :=
  let (ps,ds) := post cs rs
  if ds.Nodup then
    let c := assemble ds
    Visit.encode ds ps (fun i => get c i == 0) k crc
  else Fixed.fast cs rs k crc

theorem correct (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (k : Frames.Kind) (crc : Bool) :
    encode cs rs k crc = Import.encode cs rs k crc := by
  rw [←reducedEq v p r ne]
  simp only [encode,reduced,Weight.stagesEq]
  have eq := weights (post cs rs).2
  unfold computed at eq
  rw [eq]
  rfl

theorem active (h : Forest.Good cs rs) :
    Forest.Good (Fixed.canonical cs rs).2 (Fixed.canonical cs rs).1 ∧
    Mixed.Live (Fixed.canonical cs rs).2 (Fixed.canonical cs rs).1 := by
  have q := Import.loaded (Forest.initial h)
  have a := Graph.rootedIff.mp (Graph.targetRoots q)
  have v := Visit.certificate q.dst q.dstPlain a.2 a.1 (Weight.labels (load cs rs).2)
  have b := Graph.rootedIff.mp (Graph.targetRoots v)
  exact ⟨⟨v.dst,v.dstPlain,b.2,b.1⟩,fun _ i => Reindex.noDead v i⟩

theorem readBack (h : Forest.Good cs rs) (k : Frames.Kind) (crc : Bool)
    (w z : Nat) (f : Frames.fits k w z rs cs) :
    let a := Fixed.widths k cs rs
    Frames.read k crc a.1 a.2 (encode cs rs k crc) = some (Fixed.canonical cs rs) := by
  rw [correct h.valid h.plain h.starts h.nonempty]
  exact Fixed.readBack h.valid h.plain h.starts h.nonempty k crc w z f

theorem preserved {hash : Roots.Hash} {limit : Nat} (h : Forest.Good cs rs) (k : Frames.Kind) (crc : Bool)
    (w z : Nat) (f : Frames.fits k w z rs cs)
    (src : Frames.read m a u l raw = some (rs,cs))
    (ok : Derived.decode hash m a u l limit raw = some ys) :
    let widths := Fixed.widths k cs rs
    Derived.decode hash k crc widths.1 widths.2 limit (encode cs rs k crc) = some ys := by
  obtain ⟨g,live⟩ := active h
  exact Mixed.compact src (readBack h k crc w z f) g.valid g.starts (Forest.canonical h) live ok

theorem equivalent (h : Forest.Good cs rs) (live : Mixed.Live cs rs) (k : Frames.Kind)
    (crc : Bool) (w z : Nat) (f : Frames.fits k w z rs cs)
    (src : Frames.read m a u l raw = some (rs,cs)) (hash : Roots.Hash) (limit : Nat) :
    let widths := Fixed.widths k cs rs
    Derived.decode hash m a u l limit raw =
      Derived.decode hash k crc widths.1 widths.2 limit (encode cs rs k crc) := by
  obtain ⟨g,lives⟩ := active h
  exact Mixed.sharing hash limit src (readBack h k crc w z f) h.valid g.valid h.starts g.starts
    (Forest.canonical h) live lives
end Cells.Index

#print axioms Cells.Index.own
#print axioms Cells.Index.noneLater
#print axioms Cells.Index.keep
#print axioms Cells.Index.singleton
#print axioms Cells.Index.fold
#print axioms Cells.Index.identity
#print axioms Cells.Index.allKept
#print axioms Cells.Index.position
#print axioms Cells.Index.moved
#print axioms Cells.Index.noMerge
#print axioms Cells.Index.unchanged
#print axioms Cells.Index.bypass
#print axioms Cells.Index.reducedEq
#print axioms Cells.Index.init
#print axioms Cells.Index.update
#print axioms Cells.Index.trimmed
#print axioms Cells.Index.limited
#print axioms Cells.Index.seeded
#print axioms Cells.Index.capped
#print axioms Cells.Index.settled
#print axioms Cells.Index.weights
#print axioms Cells.Index.correct
#print axioms Cells.Index.active
#print axioms Cells.Index.readBack
#print axioms Cells.Index.preserved
#print axioms Cells.Index.equivalent


namespace Cells.Levels
open Roots (Observation Hash)

-- A cell has four possible levels. A mask bit at i separates levels i and i+1.
def rises (m i : Nat) := m.testBit i
def slot (m i : Nat) := ((List.range i).filter (rises m)).length
def count (m : Nat) := slot m 3

-- Lower endpoints select increasing significant levels. Upper endpoints
-- implement the reverse fill of unoccupied levels.
def lower (m : Nat) := (List.range 4).filter fun i => i == 0 || rises m (i-1)
def upper (m : Nat) := (List.range 4).filter fun i => i == 3 || rises m i

def low (m i : Nat) := (lower m)[slot m i]?.getD 0
def high (m i : Nat) := (upper m)[slot m i]?.getD 3

structure Bounds (m i : Nat) : Prop where
  first : low m i ≤ i
  last : i ≤ high m i
  limit : high m i ≤ 3
  lowSlot : slot m (low m i) = slot m i
  highSlot : slot m (high m i) = slot m i
  index : slot m i ≤ count m
  bits : m % 2^(low m i) = m % 2^(high m i)

instance (m i : Nat) : Decidable (Bounds m i) :=
  decidable_of_iff (low m i ≤ i ∧ i ≤ high m i ∧ high m i ≤ 3 ∧
    slot m (low m i) = slot m i ∧ slot m (high m i) = slot m i ∧
    slot m i ≤ count m ∧ m % 2^(low m i) = m % 2^(high m i))
    ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
     fun h => ⟨h.first,h.last,h.limit,h.lowSlot,h.highSlot,h.index,h.bits⟩⟩

variable {m i j : Nat}

theorem endpoints (hm : m < 8) (hi : i ≤ 3) : Bounds m i := by
  have h : ∀ x : Fin 8, ∀ y : Fin 4, Bounds x.val y.val := by decide
  exact h ⟨m,hm⟩ ⟨i,by omega⟩

theorem lengths (hm : m < 8) :
    (lower m).length = count m + 1 ∧ (upper m).length = count m + 1 ∧ count m ≤ 3 := by
  have h : ∀ x : Fin 8, (lower x.val).length = count x.val + 1 ∧
      (upper x.val).length = count x.val + 1 ∧ count x.val ≤ 3 := by decide
  exact h ⟨m,hm⟩

theorem shift (hm : m < 8) (hi : i ≤ 3) :
    slot m (low (m/2) i + 1) = slot m (min 3 (high (m/2) i + 1)) := by
  have h : ∀ x : Fin 8, ∀ y : Fin 4, slot x.val (low (x.val/2) y.val + 1) =
      slot x.val (min 3 (high (x.val/2) y.val + 1)) := by decide
  exact h ⟨m,hm⟩ ⟨i,by omega⟩

-- At corresponding child levels a proof uses the next level, clamped
-- at the upper endpoint. Sparse masks keep the same representation slot.
def atSlot (xs : List Observation) (i : Nat) := xs[i]?.getD (0,[])
def get (m : Nat) (xs : List Observation) (i : Nat) := atSlot xs (slot m i)
def payload (xs : List Observation) := 3 :: Special.entry (atSlot xs 0)
def body (m i : Nat) (xs : List Observation) (previous : Option (List Nat)) :=
  [9 + 32*(m % 2^i),70] ++ previous.getD (payload xs)

def compute (hash : Hash) (head : List Nat) (child : Observation) : Observation :=
  (child.1+1,hash (head ++ Special.depthBytes child ++ child.2))

def lowerStep (hash : Hash) (m : Nat) (xs : List Observation) (i : Nat)
    (previous : Option (List Nat)) :=
  let j := low (m/2) i
  compute hash (body (m/2) j xs previous) (get m xs (j+1))

def upperStep (hash : Hash) (m : Nat) (xs : List Observation) (i : Nat)
    (previous : Option (List Nat)) :=
  let j := high (m/2) i
  compute hash (body (m/2) j xs previous) (get m xs (min 3 (j+1)))

theorem equalStep (hash : Hash) (hm : m < 8) (hi : i ≤ 3)
    (xs : List Observation) (previous : Option (List Nat)) :
    lowerStep hash m xs i previous = upperStep hash m xs i previous := by
  simp only [lowerStep,upperStep,body,get,shift hm hi,
    (endpoints (m := m/2) (by omega) hi).bits]

-- The sweep uses one value per occupied slot. Subsequent rounds use the
-- previous digest in place of the payload and retain the original d2.
abbrev Step := Nat → Option (List Nat) → Observation

def sweep (f : Step) (indices : List Nat) (previous : Option (List Nat)) : List Observation :=
  match indices with
  | [] => []
  | i::is =>
    let x := f i previous
    x :: sweep f is (some x.2)

theorem sameSweep (hash : Hash) (hm : m < 8) (xs : List Observation)
    (indices : List Nat) (valid : ∀ i ∈ indices, i ≤ 3) (previous : Option (List Nat)) :
    sweep (lowerStep hash m xs) indices previous =
    sweep (upperStep hash m xs) indices previous := by
  induction indices generalizing previous with
  | nil => rfl
  | cons i is ih =>
    simp only [sweep,equalStep hash hm (valid i (by simp)),ih (fun j h => valid j (by simp [h]))]

def wrap (hash : Hash) (m : Nat) (xs : List Observation) :=
  sweep (lowerStep hash m xs) (lower (m/2)) none

theorem both (hash : Hash) (hm : m < 8) (xs : List Observation) :
    wrap hash m xs = sweep (upperStep hash m xs) (lower (m/2)) none := by
  exact sameSweep hash hm xs _ (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp
    (List.mem_filter.mp h).1)) _

-- Projection of the two client loops with their own lists of levels.
def front (hash : Hash) (m : Nat) (xs : List Observation) (i : Nat)
    (previous : Option (List Nat)) :=
  compute hash (body (m/2) i xs previous) (get m xs (i+1))

def back (hash : Hash) (m : Nat) (xs : List Observation) (i : Nat)
    (previous : Option (List Nat)) :=
  compute hash (body (m/2) i xs previous) (get m xs (min 3 (i+1)))

theorem enumerate (hm : m < 8) :
    (lower m).map (low m) = lower m ∧ (lower m).map (high m) = upper m := by
  have h : ∀ x : Fin 8, (lower x.val).map (low x.val) = lower x.val ∧
      (lower x.val).map (high x.val) = upper x.val := by decide
  exact h ⟨m,hm⟩

theorem reindex (f : Step) (g : Nat → Nat) (indices : List Nat) (previous : Option (List Nat)) :
    sweep f (indices.map g) previous = sweep (fun i => f (g i)) indices previous := by
  induction indices generalizing previous with
  | nil => rfl
  | cons i is ih => simp [sweep,ih]

theorem increasing (hash : Hash) (hm : m < 8) (xs : List Observation) :
    sweep (front hash m xs) (lower (m/2)) none = wrap hash m xs := by
  rw [←(enumerate (m := m/2) (by omega)).1,reindex]
  rfl

theorem descending (hash : Hash) (hm : m < 8) (xs : List Observation) :
    sweep (back hash m xs) (upper (m/2)) none = wrap hash m xs := by
  rw [←(enumerate (m := m/2) (by omega)).2,reindex,both hash hm]
  rfl

theorem agreement (hash : Hash) (hm : m < 8) (xs : List Observation) :
    sweep (front hash m xs) (lower (m/2)) none = sweep (back hash m xs) (upper (m/2)) none :=
  (increasing hash hm xs).trans (descending hash hm xs).symm

theorem size (f : Step) (indices : List Nat) (previous : Option (List Nat)) :
    (sweep f indices previous).length = indices.length := by
  induction indices generalizing previous with
  | nil => rfl
  | cons i is ih => simp [sweep,ih]

theorem wrapSize (hash : Hash) (hm : m < 8) (xs : List Observation) :
    (wrap hash m xs).length = count (m/2) + 1 := by
  rw [wrap,size,(lengths (m := m/2) (by omega)).1]

theorem shifted (hm : m < 8) (hi : i ≤ 3) :
    slot m (low (m/2) i + 1) = slot m (min 3 (i+1)) := by
  have h : ∀ x : Fin 8, ∀ y : Fin 4, slot x.val (low (x.val/2) y.val + 1) =
      slot x.val (min 3 (y.val+1)) := by decide
  exact h ⟨m,hm⟩ ⟨i,by omega⟩

theorem sweepAt (f : Step) (indices : List Nat) (previous : Option (List Nat))
    (e : indices[j]? = some i) :
    ∃ prior, (sweep f indices previous)[j]? = some (f i prior) := by
  induction indices generalizing j previous with
  | nil => simp at e
  | cons x xs ih =>
    cases j with
    | zero => simp at e;subst x; exact ⟨previous,rfl⟩
    | succ j => exact ih _ (by simpa using e)

theorem occupying (hash : Hash) (hm : m < 8) (hi : i ≤ 3) (xs : List Observation) :
    ∃ prior, get (m/2) (wrap hash m xs) i =
      compute hash (body (m/2) (low (m/2) i) xs prior) (get m xs (min 3 (i+1))) := by
  have m' : m/2 < 8 := by omega
  have b := (endpoints m' hi).index
  have a : slot (m/2) i < (lower (m/2)).length := by rw [(lengths m').1];omega
  have e : (lower (m/2))[slot (m/2) i]? = some (low (m/2) i) := by simp [low,a]
  obtain ⟨prior,h⟩ := sweepAt (front hash m xs) _ none e
  rw [increasing hash hm] at h
  refine ⟨prior,?_⟩
  unfold get atSlot
  rw [h]
  simp only [Option.getD_some,front,get,shifted hm hi,atSlot]

theorem depth (hash : Hash) (hm : m < 8) (hi : i ≤ 3) (xs : List Observation) :
    (get (m/2) (wrap hash m xs) i).1 = (get m xs (min 3 (i+1))).1+1 := by
  obtain ⟨_,e⟩ := occupying hash hm hi xs
  rw [e];rfl

def chain (hash : Hash) : Nat → Nat → List Observation → Nat × List Observation
  | 0,m,xs => (m,xs)
  | n+1,m,xs => chain hash n (m/2) (wrap hash m xs)

theorem mask (hash : Hash) (m n : Nat) (xs : List Observation) :
    (chain hash n m xs).1 = m / 2^n := by
  induction n generalizing m xs with
  | zero => simp [chain]
  | succ n ih => rw [chain,ih,Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem chainDepth (hash : Hash) (hm : m < 8) (hi : i ≤ 3) (n : Nat) (xs : List Observation) :
    let q := chain hash n m xs
    (get q.1 q.2 i).1 = (get m xs (min 3 (i+n))).1+n := by
  induction n generalizing m xs with
  | zero => simp [chain,Nat.min_eq_right hi]
  | succ n ih =>
    simp only [chain]
    rw [ih (by omega),depth hash hm (by omega),show min 3 (min 3 (i+n)+1) = min 3 (i+(n+1))
      by omega]
    omega

def fields (m : Nat) (xs : List Observation) := [1,m] ++ Special.fields xs

def data (m : Nat) (xs : List Observation) :=
  [8+32*m,2*(fields m xs).length] ++ fields m xs

def anchor (hash : Hash) (m : Nat) (xs : List Observation) :=
  xs ++ [(0,hash (data m xs))]

theorem extent {xs : List Observation} (h : Special.valid xs) :
    (Special.fields xs).length = 34*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (Special.tail h)
    have sz := (h x (by simp)).2.1
    simp [Special.fields,Special.depthBytes,sz] at ih ⊢
    omega

theorem width {xs : List Observation} (h : Special.valid xs) (len : xs.length = count m) :
    (fields m xs).length = 2+34*count m := by
  simp [fields,extent h,len]
  omega

theorem stored (hash : Hash) {xs : List Observation} (len : xs.length = count m)
    (lt : slot m i < count m) :
    get m (anchor hash m xs) i = get m xs i := by
  simp [get,atSlot,anchor,List.getElem?_append_left (by omega : slot m i < xs.length)]

theorem highest (hash : Hash) {xs : List Observation} (len : xs.length = count m)
    (eq : slot m i = count m) :
    get m (anchor hash m xs) i = (0,hash (data m xs)) := by
  simp [get,atSlot,anchor,eq,←len]

def height (m : Nat) := if m < 2 then 1 else if m < 4 then 2 else 3

theorem top (hm : m < 8) :
    slot m (min 3 (height m)) = count m ∧ m / 2^height m = 0 := by
  have h : ∀ x : Fin 8, slot x.val (min 3 (height x.val)) = count x.val ∧
      x.val / 2^height x.val = 0 := by decide
  exact h ⟨m,hm⟩

theorem rootDepth (hash : Hash) (hm : m < 8) {xs : List Observation}
    (len : xs.length = count m) :
    let q := chain hash (height m) m (anchor hash m xs)
    q.1 = 0 ∧ (get q.1 q.2 0).1 = height m := by
  refine ⟨(mask _ _ _ _).trans (top hm).2,?_⟩
  have h := chainDepth (i := 0) hash hm (by omega) (height m) (anchor hash m xs)
  simp only [Nat.zero_add,highest hash len (top hm).1] at h
  exact h

def within (m : Nat) (xs : List Observation) (limit : Nat) :=
  (List.range 4).all (fun i => decide ((get m xs i).1 ≤ limit))

def accepted (hash : Hash) (limit : Nat) : Nat → Nat → List Observation → Bool
  | 0,m,xs => within m xs limit
  | n+1,m,xs => within m xs limit && accepted hash limit n (m/2) (wrap hash m xs)

theorem allLayers (hash : Hash) (hm : m < 8) (xs : List Observation) (limit n : Nat) :
    accepted hash limit n m xs = true ↔ ∀ k ≤ n, ∀ i ≤ 3,
      (get m xs (min 3 (i+k))).1 + k ≤ limit := by
  induction n generalizing m xs with
  | zero =>
    simp only [accepted,within,List.all_eq_true,List.mem_range,decide_eq_true_eq,
      Nat.le_zero,forall_eq,Nat.add_zero]
    constructor
    · intro h i hi;rw [Nat.min_eq_right hi];exact h i (by omega)
    intro h i hi
    simpa [Nat.min_eq_right (by omega : i ≤ 3)] using h i (by omega)
  | succ n ih =>
    rw [accepted,Bool.and_eq_true,ih (by omega)]
    simp only [within,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨h,g⟩ k hk i hi
      cases k with
      | zero => simpa [Nat.min_eq_right hi] using h i (by omega)
      | succ k =>
        specialize g k (by omega) i hi
        rw [depth hash hm (by omega),show min 3 (min 3 (i+k)+1) = min 3 (i+(k+1))
          by omega] at g
        omega
    intro all
    constructor
    · intro i hi
      simpa [Nat.min_eq_right (by omega : i ≤ 3)] using all 0 (by omega) i (by omega)
    intro k hk i hi
    rw [depth hash hm (by omega),show min 3 (min 3 (i+k)+1) = min 3 (i+(k+1))
      by omega]
    specialize all (k+1) (by omega) i hi
    omega

theorem independent (hash other : Hash) (hm : m < 8) (xs : List Observation) (limit n : Nat) :
    accepted hash limit n m xs = accepted other limit n m xs := by
  apply Bool.eq_iff_iff.mpr
  rw [allLayers hash hm,allLayers other hm]

theorem heightBound (m : Nat) : height m ≤ 3 := by
  unfold height
  split <;> try split
  all_goals omega

-- At layer k, the minimum source level that can still be used is k.
-- A stored slot persists up to its upper endpoint (or the last wrapper).
def ceiling (m limit : Nat) (xs : List Observation) :=
  (List.range 4).all fun i => decide ((get m xs i).1 + min (height m) (high m i) ≤ limit)

theorem budget (hash : Hash) (hm : m < 8) (xs : List Observation) (limit : Nat) :
    accepted hash limit (height m) m xs = ceiling m limit xs := by
  apply Bool.eq_iff_iff.mpr
  rw [allLayers hash hm]
  simp only [ceiling,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h i hi
    have e := endpoints hm (i := i) (by omega)
    let k := min (height m) (high m i)
    have last := e.limit
    have b : k ≤ high m i := Nat.min_le_right _ _
    have v : high m i-k ≤ 3 := by omega
    have p := h k (Nat.min_le_left _ _) _ v
    rw [Nat.sub_add_cancel b,Nat.min_eq_right last] at p
    simpa only [get,e.highSlot] using p
  intro h k hk i hi
  have b := heightBound m
  have q : min 3 (i+k) ≤ 3 := by omega
  have x := (endpoints hm q).last
  exact Nat.le_trans (Nat.add_le_add_left (by omega) _) (h _ (by omega : min 3 (i+k) < 4))

theorem minimal (hm : m < 8) (p : 0 < m) (n : Nat) :
    m / 2^n = 0 ↔ height m ≤ n := by
  rw [Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]
  by_cases h : n < 3
  · have finite : ∀ x : Fin 8, ∀ y : Fin 3, 0 < x.val →
        (x.val < 2^y.val ↔ height x.val ≤ y.val) := by decide
    exact finite ⟨m,hm⟩ ⟨n,h⟩ p
  have large : 2^3 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := heightBound m
  omega

theorem dataWidth {xs : List Observation} (h : Special.valid xs) (len : xs.length = count m) :
    data m xs = [8+32*m, 4+68*count m, 1,m] ++ xs.flatMap Prod.snd ++
      xs.flatMap Special.depthBytes := by
  rw [data,width h len,show 2*(2+34*count m) = 4+68*count m by omega]
  simp [fields,Special.fields]

theorem first (hash : Hash) (m : Nat) (xs : List Observation) :
    front hash m xs 0 none =
      let c := get m xs 1
      (c.1+1,hash ([9,70,3] ++ Special.entry (atSlot xs 0) ++ Special.depthBytes c ++ c.2)) := by
  simp [front,compute,body,payload,List.append_assoc,Nat.mod_one]

theorem later (hash : Hash) (m i : Nat) (xs : List Observation) (prior : List Nat) :
    front hash m xs i (some prior) =
      let c := get m xs (i+1)
      (c.1+1,hash ([9+32*((m/2)%2^i),70] ++ prior ++ Special.depthBytes c ++ c.2)) := by
  rfl

theorem byteSize (m : Nat) (xs : List Observation) (previous : Option (List Nat)) (i : Nat)
    (length : (atSlot xs 0).2.length = 32) (prev : ∀ p, previous = some p → p.length = 32) :
    (body m i xs previous).length = if previous.isSome then 34 else 37 := by
  cases previous with
  | none => simp [body,payload,Special.entry,Special.depthBytes,length]
  | some p => simp [body,prev p rfl]

end Cells.Levels

#print axioms Cells.Levels.endpoints
#print axioms Cells.Levels.lengths
#print axioms Cells.Levels.shift
#print axioms Cells.Levels.equalStep
#print axioms Cells.Levels.sameSweep
#print axioms Cells.Levels.both
#print axioms Cells.Levels.enumerate
#print axioms Cells.Levels.reindex
#print axioms Cells.Levels.increasing
#print axioms Cells.Levels.descending
#print axioms Cells.Levels.agreement
#print axioms Cells.Levels.size
#print axioms Cells.Levels.wrapSize
#print axioms Cells.Levels.shifted
#print axioms Cells.Levels.sweepAt
#print axioms Cells.Levels.occupying
#print axioms Cells.Levels.depth
#print axioms Cells.Levels.mask
#print axioms Cells.Levels.chainDepth
#print axioms Cells.Levels.extent
#print axioms Cells.Levels.width
#print axioms Cells.Levels.stored
#print axioms Cells.Levels.highest
#print axioms Cells.Levels.top
#print axioms Cells.Levels.rootDepth
#print axioms Cells.Levels.allLayers
#print axioms Cells.Levels.independent
#print axioms Cells.Levels.heightBound
#print axioms Cells.Levels.budget
#print axioms Cells.Levels.minimal
#print axioms Cells.Levels.dataWidth
#print axioms Cells.Levels.first
#print axioms Cells.Levels.later
#print axioms Cells.Levels.byteSize


namespace Cells.Envelope
open Wide

abbrev Header := List Nat × Nat × List Nat
def headBytes (rs : List Nat) (n : Nat) (tail : List Nat) :=
  emit 4 rs.length ++ (many 4 rs ++ (emit 4 n ++ tail))

def checkRoots (size count : Nat) := decide (0 < count ∧ count ≤ 16384 ∧ count ≤ size)
def checkNodes (size n : Nat) := decide (0 < n ∧ n ≤ 1048576 ∧ n ≤ size)
def header (raw : List Nat) : Option Header := do
  let (count,a) ← consume 4 raw
  if !(checkRoots raw.length count) then none else
  let (rs,b) ← takeMany 4 count a
  let (n,tail) ← consume 4 b
  if checkNodes raw.length n && rs.all (· < n) then some (rs,n,tail) else none

def Fits (size : Nat) (rs : List Nat) (n : Nat) :=
  (0 < rs.length ∧ rs.length ≤ 16384 ∧ rs.length ≤ size) ∧
  (0 < n ∧ n ≤ 1048576 ∧ n ≤ size) ∧ ∀ i ∈ rs, i < n

variable {raw rs tail bs payload : List Nat} {n size bound mode : Nat}

theorem extract (bytes : Inverse.Bytes raw) (e : header raw = some (rs,n,tail)) :
    Fits raw.length rs n ∧ raw = headBytes rs n tail := by
  unfold header at e
  obtain ⟨⟨r,a⟩,hr,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  rename_i positive
  obtain ⟨⟨xs,b⟩,hx,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨num,body⟩,hm,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · rename_i bounds
    cases e
    obtain ⟨_,l,ha⟩ := Inverse.wordRead bytes hr
    obtain ⟨eq,_,k,hb⟩ := Inverse.listRead ha hx
    obtain ⟨_,q,_⟩ := Inverse.wordRead hb hm
    simp [checkRoots] at positive
    simp [checkNodes,List.all_eq_true] at bounds
    refine ⟨⟨by rw [eq]; omega,bounds⟩,?_⟩
    simp only [headBytes,eq,l,k,q]
  contradiction

theorem parse (fits : Fits raw.length rs n) (e : raw = headBytes rs n tail) :
    header raw = some (rs,n,tail) := by
  subst raw
  have size : rs.length < 256^4 := Nat.lt_of_le_of_lt fits.1.2.1 (by decide)
  have nodes : n < 256^4 := Nat.lt_of_le_of_lt fits.2.1.2.1 (by decide)
  have all : ∀ i ∈ rs, i < 256^4 := fun i h => Nat.lt_trans (fits.2.2 i h) nodes
  have a : checkRoots (headBytes rs n tail).length rs.length = true := decide_eq_true fits.1
  have b : checkNodes (headBytes rs n tail).length n = true := decide_eq_true fits.2.1
  unfold header
  have x := word 4 rs.length size (many 4 rs ++ (emit 4 n ++ tail))
  change consume 4 (headBytes rs n tail) = some _ at x
  rw [x]
  simp [a,b,sequence 4 rs _ all,word 4 n nodes]
  exact fits.2.2

theorem criterion (bytes : Inverse.Bytes raw) :
    header raw = some (rs,n,tail) ↔ Fits raw.length rs n ∧ raw = headBytes rs n tail :=
  ⟨extract bytes,fun ⟨h,e⟩ => parse h e⟩

theorem extent (bytes : Inverse.Bytes raw) (e : header raw = some (rs,n,tail)) :
    raw.length = 8 + rs.length * 4 + tail.length := by
  rw [(extract bytes e).2,headBytes]
  simp only [List.length_append,Frame.emitLength,Frames.manyLength]
  omega

theorem capacity (bytes : Inverse.Bytes raw) (e : header raw = some (rs,n,tail))
    (limit : raw.length ≤ 65536) : rs.length ≤ 16382 := by
  have := extent bytes e
  omega

theorem refusal (bytes : Inverse.Bytes raw) :
    header raw = none ↔ ¬ ∃ xs m t, Fits raw.length xs m ∧ raw = headBytes xs m t := by
  constructor
  · rintro miss ⟨xs,m,t,h,e⟩
    rw [parse h e] at miss
    contradiction
  · intro bad
    cases e : header raw with
    | none => rfl
    | some x => exact False.elim (bad ⟨_,_,_,extract bytes e⟩)

-- Canonical final LZ4 sequence, one token and at most one length extension.
def literal (xs : List Nat) :=
  if xs.length < 15 then (16*xs.length)::xs else 240::(xs.length-15)::xs

def inflate (xs : List Nat) : Option (List Nat) :=
  match xs with
  | [] => none
  | token::rest =>
    if token < 240 then
      if token = 16*rest.length then some rest else none
    else match rest with
      | [] => none
      | k::t => if token = 240 ∧ k < 255 ∧ t.length = 15+k then some t else none

theorem short (h : bs.length < 15) : inflate (literal bs) = some bs := by
  simp [literal,h,inflate,show 16*bs.length < 240 by omega]

theorem extended (h : 15 ≤ bs.length) (b : bs.length < 270) :
    inflate (literal bs) = some bs := by
  simp [literal,Nat.not_lt.mpr h,inflate,show bs.length-15 < 255 by omega,
    show 15+(bs.length-15) = bs.length by omega]

theorem expand (b : bs.length < 270) : inflate (literal bs) = some bs := by
  by_cases h : bs.length < 15
  · exact short h
  exact extended (by omega) b

theorem canonical (e : inflate payload = some bs) :
    bs.length < 270 ∧ payload = literal bs := by
  cases payload with
  | nil => contradiction
  | cons token rest =>
    unfold inflate at e
    dsimp only at e
    split at e
    · split at e
      · cases e
        simp only [literal,show bs.length < 15 by omega, ↓reduceIte]
        exact ⟨by omega,by congr 1⟩
      contradiction
    cases rest with
    | nil => contradiction
    | cons k t =>
      dsimp only at e
      split at e
      · cases e
        simp only [literal,show ¬ bs.length < 15 by omega, ↓reduceIte]
        exact ⟨by omega,by congr 1 <;> first | omega | congr 1 <;> omega⟩
      contradiction

theorem literalIff : inflate payload = some bs ↔ bs.length < 270 ∧ payload = literal bs :=
  ⟨canonical,fun ⟨b,h⟩ => h.symm ▸ expand b⟩

inductive Stage where
  | baseline (body : List Nat)
  | improved (fields : Header)
  deriving DecidableEq

def accept (alg limit : Nat) (body : List Nat) : Option Stage :=
  if 0 < body.length ∧ body.length ≤ limit ∧ limit ≤ 65536 then
    match alg with
    | 0 => some (.baseline body)
    | 1 => if body.length = limit then (header body).map Stage.improved else none
    | _ => none
  else none

def openWith (decoder : List Nat → Option (List Nat)) (wire : List Nat) : Option Stage := do
  let alg::rest := wire | none
  let (limit,block) ← consume 4 rest
  if limit = 0 ∨ limit > 65536 ∨ alg > 1 then none else
    let body ← decoder block
    accept alg limit body

def packet (alg limit : Nat) (xs : List Nat) := alg :: (emit 4 limit ++ literal xs)

theorem dispatch (b : bound < 256^4) (h : bs.length < 270) :
    openWith inflate (packet mode bound bs) = accept mode bound bs := by
  simp [openWith,packet,word 4 _ b,expand h]
  intro bad
  unfold accept
  split
  · cases mode with
    | zero => omega
    | succ k => cases k with
      | zero => omega
      | succ => rfl
  rfl

theorem baseline (b : bound < 256^4) (h : bs.length < 270) :
    openWith inflate (packet 0 bound bs) = some (.baseline bs) ↔
      0 < bs.length ∧ bs.length ≤ bound ∧ bound ≤ 65536 := by
  rw [dispatch b h]
  simp [accept]

theorem improved (b : bound < 256^4) (h : bs.length < 270) (bytes : Inverse.Bytes bs) :
    openWith inflate (packet 1 bound bs) = some (.improved (rs,n,tail)) ↔
      (0 < bs.length ∧ bs.length ≤ bound ∧ bound ≤ 65536) ∧ bs.length = bound ∧
      Fits bs.length rs n ∧ bs = headBytes rs n tail := by
  rw [dispatch b h,← criterion bytes]
  simp [accept]

theorem noState (decoder : List Nat → Option (List Nat)) (bad : mode > 1) :
    openWith decoder (mode::raw) = none := by
  simp [openWith,bad]

theorem unpack (decoder : List Nat → Option (List Nat)) {stage : Stage}
    (bytes : Inverse.Bytes raw) (ok : openWith decoder (mode::raw) = some stage) :
    ∃ lim block body, raw = emit 4 lim ++ block ∧
      (0 < lim ∧ lim ≤ 65536 ∧ mode ≤ 1) ∧ decoder block = some body ∧
      accept mode lim body = some stage := by
  unfold openWith at ok
  obtain ⟨⟨lim,block⟩,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at rest
  split at rest
  · contradiction
  obtain ⟨body,dec,acc⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨lim,block,body,(Inverse.wordRead bytes read).2.1,by omega,dec,acc⟩

theorem invert {stage : Stage} (bytes : Inverse.Bytes raw)
    (ok : openWith inflate (mode::raw) = some stage) :
    ∃ lim body, mode::raw = packet mode lim body ∧ lim ≤ 65536 ∧
      body.length < 270 ∧ accept mode lim body = some stage := by
  obtain ⟨lim,block,body,eq,bound,d,a⟩ := unpack inflate bytes ok
  obtain ⟨size,blockEq⟩ := canonical d
  exact ⟨lim,body,by rw [packet,eq,blockEq],bound.2.1,size,a⟩

theorem bounded (decoder : List Nat → Option (List Nat))
    (bytes : Inverse.Bytes raw)
    (ok : openWith decoder (mode::raw) = some (.baseline bs)) :
    mode = 0 ∧ 0 < bs.length ∧ bs.length ≤ 65536 := by
  obtain ⟨lim,block,body,_,_,_,a⟩ := unpack decoder bytes ok
  unfold accept at a
  split at a
  · split at a
    · cases a
      exact ⟨rfl,by omega⟩
    · split at a
      · simp at a
      contradiction
    contradiction
  contradiction

theorem exactSize (decoder : List Nat → Option (List Nat))
    (bytes : Inverse.Bytes raw)
    (ok : openWith decoder (mode::raw) = some (.improved (rs,n,tail))) :
    mode = 1 ∧ ∃ block body, raw = emit 4 body.length ++ block ∧
      decoder block = some body ∧ body.length ≤ 65536 ∧ header body = some (rs,n,tail) := by
  obtain ⟨lim,block,body,eq,b,dec,a⟩ := unpack decoder bytes ok
  unfold accept at a
  split at a
  · split at a
    · cases a
    · split at a
      · rename_i size
        exact ⟨rfl,block,body,by rw [size,eq],dec,by omega,by simpa using a⟩
      contradiction
    contradiction
  contradiction

theorem improvedBound (decoder : List Nat → Option (List Nat))
    (bytes : Inverse.Bytes raw)
    (output : ∀ block body, decoder block = some body → Inverse.Bytes body)
    (ok : openWith decoder (mode::raw) = some (.improved (rs,n,tail))) :
    rs.length ≤ 16382 ∧ n ≤ 65536 ∧ ∀ i ∈ rs, i < n := by
  obtain ⟨_,block,body,_,dec,limit,e⟩ := exactSize decoder bytes ok
  have h := output block body dec
  have f := (extract h e).1
  exact ⟨capacity h e limit,Nat.le_trans f.2.1.2.2 limit,f.2.2⟩

end Cells.Envelope

#print axioms Cells.Envelope.extract
#print axioms Cells.Envelope.parse
#print axioms Cells.Envelope.criterion
#print axioms Cells.Envelope.extent
#print axioms Cells.Envelope.capacity
#print axioms Cells.Envelope.refusal
#print axioms Cells.Envelope.short
#print axioms Cells.Envelope.extended
#print axioms Cells.Envelope.expand
#print axioms Cells.Envelope.canonical
#print axioms Cells.Envelope.literalIff
#print axioms Cells.Envelope.dispatch
#print axioms Cells.Envelope.baseline
#print axioms Cells.Envelope.improved
#print axioms Cells.Envelope.noState
#print axioms Cells.Envelope.unpack
#print axioms Cells.Envelope.invert
#print axioms Cells.Envelope.bounded
#print axioms Cells.Envelope.exactSize
#print axioms Cells.Envelope.improvedBound


namespace Cells.Window

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq

def Span.inside (s w : Span) := w.start ≤ s.start ∧ s.stop ≤ w.stop

def Span.cut (s : Span) (source : List Nat) :=
  (source.drop s.start).take (s.stop-s.start)

def Span.localize (s w : Span) : Span := ⟨s.start-w.start,s.stop-w.start⟩

def fresh (base cap : Nat) (s : Span) : Span :=
  ⟨max (s.stop-cap) base,s.stop⟩

def advance (base cap : Nat) (s w : Span) :=
  if s.start < w.start ∨ w.stop < s.stop then fresh base cap s else w

def Safe (base cap size : Nat) (s : Span) :=
  base ≤ s.start ∧ s.start ≤ s.stop ∧ s.stop ≤ size ∧ s.stop-s.start ≤ cap

variable {base cap size : Nat} {s w : Span} {source : List Nat}

theorem refill (h : Safe base cap size s) :
    s.inside (fresh base cap s) ∧ Safe base cap size (fresh base cap s) := by
  simp only [fresh,Span.inside,Safe] at *
  omega

theorem cover (h : Safe base cap size s) : s.inside (advance base cap s w) := by
  unfold advance
  split
  · exact (refill h).1
  unfold Span.inside
  omega

theorem safe (h : Safe base cap size s) (hw : Safe base cap size w) :
    Safe base cap size (advance base cap s w) := by
  unfold advance
  split
  · exact (refill h).2
  exact hw

theorem slice (inside : s.inside w) :
    (s.localize w).cut (w.cut source) = s.cut source := by
  unfold Span.inside at inside
  simp only [Span.cut,Span.localize,List.drop_take,List.drop_drop,List.take_take]
  rw [show w.start+(s.start-w.start)=s.start by omega,
    show s.stop-w.start-(s.start-w.start)=s.stop-s.start by omega]
  congr 1
  omega

theorem length (h : Safe base cap source.length s) :
    (s.cut source).length = s.stop-s.start := by
  unfold Safe at h
  simp only [Span.cut,List.length_take,List.length_drop]
  omega

theorem access (h : Safe base cap size s) :
    (s.localize (advance base cap s w)).cut ((advance base cap s w).cut source) =
      s.cut source :=
  slice (cover h)

theorem initial (positive : s.start < s.stop) :
    advance base cap s ⟨0,0⟩ = fresh base cap s := by
  simp [advance,show 0 < s.stop by omega]

def scan (base cap : Nat) (data : List Nat) : Span → List Span → List (List Nat)
  | _,[] => []
  | cache,c::cs =>
    let next := advance base cap c cache
    (c.localize next).cut (next.cut data) :: scan base cap data next cs

def spans (base : Nat) : List (List Nat) → List Span
  | [] => []
  | chunk::rest =>
    let stop := base+chunk.length
    ⟨base,stop⟩ :: spans stop rest

variable {chunks : List (List Nat)} {xs : List Span} {before after : List Nat}

theorem same (h : ∀ x ∈ xs, Safe base cap source.length x) :
    scan base cap source w xs = xs.map (fun c => c.cut source) := by
  induction xs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    simp only [scan,List.map_cons,access (h c (by simp)),ih (fun x hx => h x (by simp [hx]))]

theorem offsets (h : ∀ c ∈ chunks, c.length ≤ cap)
    (lo : base ≤ before.length) :
    ∀ x ∈ spans before.length chunks,
      Safe base cap (before ++ chunks.flatten ++ after).length x := by
  induction chunks generalizing before with
  | nil => simp [spans]
  | cons c cs ih =>
    intro x hx
    simp only [spans,List.mem_cons] at hx
    rcases hx with hx | hx
    · subst x
      have := h c (by simp)
      simp only [Safe,List.length_append,List.flatten_cons]
      omega
    · have step := ih (fun t ht => h t (by simp [ht])) (before:=before++c)
        (by simp;omega) x (by simpa using hx)
      simpa only [List.flatten_cons,List.append_assoc] using step

theorem readBack :
    (spans before.length chunks).map
      (fun c => c.cut (before ++ chunks.flatten ++ after)) = chunks := by
  induction chunks generalizing before with
  | nil => rfl
  | cons c cs ih =>
    have rest := ih (before:=before++c)
    simp only [List.length_append,List.append_assoc] at rest
    simp only [spans,List.flatten_cons,List.map_cons,List.append_assoc,rest]
    simp [Span.cut]

theorem reverse (h : ∀ c ∈ chunks, c.length ≤ cap) :
    scan before.length cap (before ++ chunks.flatten ++ after) w
      (spans before.length chunks).reverse = chunks.reverse := by
  rw [same, List.map_reverse,readBack]
  intro x hx
  exact offsets h (after:=after) (Nat.le_refl _) x (by simpa using hx)

variable {width : Nat} {item : Marked.Item} {items : List Marked.Item}

theorem bound (fit : width ≤ 4) (ok : Marked.valid width item) :
    (Marked.wire width item).length ≤ 180 := by
  have refs := Nat.mul_le_mul ok.1.1.1 fit
  have bytes := ok.1.1.2.2.1
  have extra : item.2.length ≤ 34 := by
    rcases ok.2.1 with h|h <;> simp [h]
  simp only [Marked.wire,List.length_cons,List.length_append,Frames.manyLength]
  have flag : item.1.odd.toNat ≤ 1 := by cases item.1.odd <;> decide
  omega

def readItems (width : Nat) (before after : List Nat) (chunks : List (List Nat)) :=
  let source := before ++ chunks.flatten ++ after
  (scan before.length 65536 source ⟨0,0⟩
    (spans before.length chunks).reverse).map (Marked.read width)

theorem records (fit : width ≤ 4) (ok : ∀ t ∈ items, Marked.valid width t) :
    readItems width before after (items.map (Marked.wire width)) =
      items.reverse.map (fun t => some (t,[])) := by
  simp only [readItems]
  rw [reverse,← List.map_reverse,List.map_map]
  · apply List.map_congr_left
    intro x h
    simpa using Marked.record width x [] (ok x (by simpa using h))
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  exact Nat.le_trans (bound fit (ok t ht)) (by decide)

-- File preflight, projected onto sizes returned by the descriptor parser.
-- Indexed ends here are already stripped of any cache bit.
def ends (off : Nat) : List Nat → List Nat
  | [] => []
  | n::ns => (off+n)::ends (off+n) ns

def readEnd (indexed : Bool) (entries : List Nat) (total : Nat) := if indexed then entries.head? else some total

def check (total : Nat) (indexed : Bool) (off : Nat) :
    List Nat → List Nat → Option (List Nat)
  | [],given => if off = total && given.isEmpty then some [] else none
  | n::ns,given => do
    let limit ← readEnd indexed given total
    let next := off+n
    if n < 2 || n > 282 || next > limit || (indexed && next != limit) then none else
    let rest ← check total indexed next ns (if indexed then given.tail else given)
    pure (next::rest)

def Bounded (ns : List Nat) := ∀ n ∈ ns, 2 ≤ n ∧ n ≤ 282

variable {off total : Nat} {ns given result : List Nat} {indexed : Bool}

theorem required (e : check total indexed off ns given = some result) :
    Bounded ns ∧ off + ns.sum = total ∧ result = ends off ns ∧
    given = (if indexed then result else []) := by
  induction ns generalizing given off result with
  | nil =>
    cases indexed <;> simp [check,Bounded,ends] at * <;> simp [e]
  | cons n ns ih =>
    simp only [check] at e
    obtain ⟨limit,h,e⟩ := Option.bind_eq_some_iff.mp e
    split at e
    · contradiction
    rename_i guard
    obtain ⟨rest,r,v⟩ := Option.bind_eq_some_iff.mp e
    cases v
    obtain ⟨dom,len,exactEnds,eq⟩ := ih r
    refine ⟨?_,?_,?_,?_⟩
    · simp only [Bounded,List.mem_cons] at *
      rintro x (rfl|hx)
      · simp at *;omega
      exact dom x hx
    · simp only [List.sum_cons];omega
    · rw [ends,exactEnds]
    cases indexed
    · exact eq
    cases given with
    | nil => contradiction
    | cons j js =>
      simp [readEnd] at h
      simp only [ite_true,List.tail_cons] at eq
      simp at guard
      simp [eq,show j = off+n by omega]

theorem sufficient (bounds : Bounded ns) (len : off + ns.sum = total) :
    check total indexed off ns (if indexed then ends off ns else []) = some (ends off ns) := by
  induction ns generalizing off with
  | nil => simp [check,ends,← len]
  | cons n ns ih =>
    have hn := bounds n (by simp)
    have ok := ih (off:=off+n) (fun t ht => bounds t (by simp [ht]))
      (by simp only [List.sum_cons] at len;omega)
    simp only [List.sum_cons] at len
    cases indexed <;> simp [check,readEnd,ends,show ¬ n < 2 by omega,show ¬ 282 < n by omega,
      show ¬ total < off+n by omega] at ok ⊢ <;> simp [ok]

theorem criterion : check total indexed off ns given = some result ↔
    Bounded ns ∧ off + ns.sum = total ∧ result = ends off ns ∧
    given = (if indexed then result else []) := by
  constructor
  · exact required
  rintro ⟨dom,len,rfl,rfl⟩
  exact sufficient dom len

theorem refused : check total indexed off ns given = none ↔
    ¬ (Bounded ns ∧ off + ns.sum = total ∧ given = (if indexed then ends off ns else [])) := by
  constructor
  · rintro bad ⟨dom,len,rfl⟩
    rw [sufficient dom len] at bad
    contradiction
  intro bad
  cases e : check total indexed off ns given with
  | none => rfl
  | some xs =>
    obtain ⟨dom,len,rfl,eq⟩ := required e
    exact False.elim (bad ⟨dom,len,eq⟩)

theorem stops : (spans off chunks).map Span.stop = ends off (chunks.map List.length) := by
  induction chunks generalizing off with
  | nil => rfl
  | cons c cs ih => simp [spans,ends,ih]

theorem rebased : ends (base+off) ns = (ends off ns).map (base+·) := by
  induction ns generalizing off with
  | nil => rfl
  | cons n ns ih => simp only [ends,List.map_cons,Nat.add_assoc,ih]

theorem complete (ok : check total indexed 0 (chunks.map List.length) given = some result) :
    (spans before.length chunks).map Span.stop = result.map (before.length+·) ∧
    scan before.length 65536 (before ++ chunks.flatten ++ after) ⟨0,0⟩
      (spans before.length chunks).reverse = chunks.reverse := by
  obtain ⟨dom,_,rfl,_⟩ := required ok
  constructor
  · rw [stops,← rebased,Nat.add_zero]
  apply reverse
  intro c hc
  exact Nat.le_trans (dom c.length (List.mem_map_of_mem hc)).2 (by decide)


theorem accessed (h : Safe base cap source.length s)
    (old : Safe base cap source.length w ∨ (w = ⟨0,0⟩ ∧ s.start < s.stop)) :
    let next := advance base cap s w
    Safe base cap source.length next ∧
      (next.cut source).length ≤ cap ∧
      (s.localize next).stop ≤ (next.cut source).length := by
  have hw : Safe base cap source.length (advance base cap s w) := by
    rcases old with hw|⟨rfl,hpos⟩
    · exact safe h hw
    rw [initial hpos]
    exact (refill h).2
  have hs : s.inside (advance base cap s w) := cover h
  dsimp only
  refine ⟨hw,?_,?_⟩
  · rw [length hw]
    exact hw.2.2.2
  · rw [length hw]
    exact Nat.sub_le_sub_right hs.2 _
end Cells.Window

#print axioms Cells.Window.refill
#print axioms Cells.Window.cover
#print axioms Cells.Window.safe
#print axioms Cells.Window.slice
#print axioms Cells.Window.length
#print axioms Cells.Window.access
#print axioms Cells.Window.initial
#print axioms Cells.Window.same
#print axioms Cells.Window.offsets
#print axioms Cells.Window.readBack
#print axioms Cells.Window.reverse
#print axioms Cells.Window.bound
#print axioms Cells.Window.records
#print axioms Cells.Window.required
#print axioms Cells.Window.sufficient
#print axioms Cells.Window.criterion
#print axioms Cells.Window.refused
#print axioms Cells.Window.stops
#print axioms Cells.Window.rebased
#print axioms Cells.Window.complete
#print axioms Cells.Window.accessed

namespace Cells.Reached
open Reindex (Reach)

abbrev Bits := Nat → Nat

def marked (s : Bits) (i : Nat) := (s (i/64)).testBit (i%64)
def mark (s : Bits) (i : Nat) : Bits := fun w =>
  if i/64 = w then s w ||| (1 <<< (i%64)) else s w

def put (s : Bits) (ns : List Nat) := ns.foldl mark s

def forward (i : Nat) (s : Bits) : List Record → Bool
  | [] => true
  | c::cs => marked s i && forward (i+1) (put s c.refs) cs

def walk (cs : List Record) (rs : List Nat) :=
  forward 0 (put (fun _ => 0) rs) cs

variable {i j n : Nat} {cs ds : List Record} {rs : List Nat} {s : Bits} {c : Record}

theorem within (h : i < n) : i/64 < (n+63)/64 ∧ i%64 < 64 := by omega

theorem allocation (n : Nat) : (n+63)/64 * 64 ≥ n ∧ (n+63)/64 * 64 < n+64 := by omega

theorem hit : marked (mark s i) j = true ↔ marked s j = true ∨ i = j := by
  unfold marked mark
  split
  · simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true]
    simp
    have t (k : Nat) : Nat.testBit 1 k = true ↔ k = 0 := by
      cases k with
      | zero => decide
      | succ n => simp [Nat.testBit_succ]
    rw [t]
    apply or_congr_right
    omega
  · have neq : i ≠ j := by intro h;subst i;contradiction
    simp [neq]

theorem batch : marked (put s rs) j = true ↔ marked s j = true ∨ j ∈ rs := by
  induction rs generalizing s with
  | nil => simp [put]
  | cons i rs ih =>
    change marked (put (mark s i) rs) j = true ↔ _
    rw [ih,hit,List.mem_cons,or_assoc,eq_comm (a:=i)]

theorem seed : marked (put (fun _ => 0) rs) j = true ↔ j ∈ rs := by
  rw [batch]
  simp [marked]

def Known (cs : List Record) (rs : List Nat) (i : Nat) (s : Bits) :=
  (∀ j, marked s j = true → Reach cs rs j) ∧
  (∀ j ∈ rs, marked s j = true) ∧
  ∀ a < i, ∀ c, cs[a]? = some c → ∀ j ∈ c.refs, marked s j = true

theorem initial : Known cs rs 0 (put (fun _ => 0) rs) := by
  refine ⟨fun j h => .root (seed.mp h),fun j h => seed.mpr h,?_⟩
  intro a h
  omega

theorem current (v : Depth.Valid cs) (k : Known cs rs i s) :
    marked s i = true ↔ Reach cs rs i := by
  refine ⟨k.1 i,?_⟩
  intro h
  cases h with
  | root r => exact k.2.1 _ r
  | edge _ a b =>
    have lt := (v _ (Depth.listed a) _ b).1
    exact k.2.2 _ lt _ a _ b

theorem advance (k : Known cs rs i s) (h : marked s i = true)
    (a : cs[i]? = some c) : Known cs rs (i+1) (put s c.refs) := by
  refine ⟨?_,fun j b => batch.mpr (.inl (k.2.1 _ b)),?_⟩
  · intro j b
    rcases batch.mp b with old|new
    · exact k.1 _ old
    exact .edge (k.1 _ h) a new
  intro p hp x eq j ref
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with lt|rfl
  · exact batch.mpr (.inl (k.2.2 _ lt _ eq _ ref))
  rw [a] at eq
  cases eq
  exact batch.mpr (.inr ref)

theorem suffix (v : Depth.Valid cs) (k : Known cs rs i s) (d : cs.drop i = ds) :
    forward i s ds = true ↔ ∀ j, i ≤ j → j < cs.length → Reach cs rs j := by
  induction ds generalizing i s with
  | nil =>
    have := List.drop_eq_nil_iff.mp d
    exact ⟨fun _ j a b => by omega,fun _ => rfl⟩
  | cons c ds ih =>
    have a : cs[i]? = some c := by simpa using congrArg List.head? d
    have b : cs.drop (i+1) = ds := by simpa using congrArg (List.drop 1) d
    rw [forward,Bool.and_eq_true]
    constructor
    · rintro ⟨ok,rest⟩ j lo hi
      rcases Nat.lt_or_eq_of_le lo with lt|rfl
      · exact (ih (advance k ok a) b).mp rest _ lt hi
      exact k.1 _ ok
    · intro h
      have ok := (current v k).mpr (h _ (Nat.le_refl _) (List.getElem?_eq_some_iff.mp a).choose)
      exact ⟨ok,(ih (advance k ok a) b).mpr (fun j lo hi => h j (by omega) hi)⟩

theorem all (v : Depth.Valid cs) :
    walk cs rs = true ↔ ∀ j < cs.length, Reach cs rs j := by
  simpa [walk] using suffix (rs:=rs) v initial (List.drop_zero (l:=cs))

theorem refused (v : Depth.Valid cs) :
    walk cs rs = false ↔ ∃ j < cs.length, ¬ Reach cs rs j := by
  simp only [← Bool.not_eq_true,all v,Classical.not_forall,exists_prop]

def Fits (n : Nat) (a : Bits) :=
  (∀ w, (n+63)/64 ≤ w → a w = 0) ∧ ∀ w, a w < 2^64

theorem empty (n : Nat) : Fits n (fun _ => 0) := by
  simp [Fits]

theorem stored (h : Fits n s) (hi : i < n) : Fits n (mark s i) := by
  obtain ⟨index,bit⟩ := within hi
  constructor
  · intro w hw
    simp [mark,show i/64 ≠ w by omega,h.1 _ hw]
  intro w
  unfold mark
  split
  · exact Nat.or_lt_two_pow (h.2 _) (by rw [Nat.shiftLeft_eq,Nat.one_mul];exact Nat.pow_lt_pow_right (by decide) bit)
  exact h.2 _

theorem fitted (h : Fits n s) (hi : ∀ j ∈ rs, j < n) : Fits n (put s rs) := by
  induction rs generalizing s with
  | nil => exact h
  | cons i rs ih =>
    exact ih (stored h (hi i (by simp))) (fun j hj => hi j (by simp [hj]))

theorem owners (r : ∀ i ∈ rs, i < cs.length) :
    Fits cs.length (put (fun _ => 0) rs) :=
  fitted (empty _) r

theorem children (v : Depth.Valid cs) (a : cs[i]? = some c)
    (h : Fits cs.length s) : Fits cs.length (put s c.refs) :=
  fitted h (fun _ b => (v _ (Depth.listed a) _ b).2)

def first (i : Nat) (s : Bits) : List Record → Option Nat
  | [] => none
  | c::cs => if marked s i then first (i+1) (put s c.refs) cs else some i

theorem firstAbsent : first i s ds = none ↔ forward i s ds = true := by
  induction ds generalizing i s with
  | nil => simp [first,forward]
  | cons c ds ih =>
    cases h : marked s i <;> simp [first,forward,h,ih]

theorem earliest (v : Depth.Valid cs) (k : Known cs rs i s) (d : cs.drop i = ds)
    (bad : first i s ds = some j) :
    i ≤ j ∧ j < cs.length ∧ ¬ Reach cs rs j ∧
      ∀ p, i ≤ p → p < j → Reach cs rs p := by
  induction ds generalizing i s with
  | nil => contradiction
  | cons c ds ih =>
    have a : cs[i]? = some c := by simpa using congrArg List.head? d
    have b : cs.drop (i+1) = ds := by simpa using congrArg (List.drop 1) d
    rw [first] at bad
    split at bad
    · rename_i ok
      obtain ⟨lo,hi,h,prev⟩ := ih (advance k ok a) b bad
      refine ⟨by omega,hi,h,?_⟩
      intro p hp lt
      rcases Nat.lt_or_eq_of_le hp with gt|rfl
      · exact prev _ gt lt
      exact k.1 _ ok
    · rename_i miss
      cases bad
      exact ⟨Nat.le_refl _,(List.getElem?_eq_some_iff.mp a).choose,mt (current v k).mpr miss,
        fun _ _ _ => by omega⟩

def preflight (cs : List Record) (rs : List Nat) (total : Nat) (indexed : Bool)
    (offsets : List Nat) (chunks : List (List Nat)) := do
  let result ← Window.check total indexed 0 (chunks.map List.length) offsets
  if chunks.length = cs.length ∧ walk cs rs then some result else none

theorem storage {chunks : List (List Nat)} {total : Nat} {indexed : Bool}
    {offsets result : List Nat} (v : Depth.Valid cs)
    (ok : preflight cs rs total indexed offsets chunks = some result)
    (before after : List Nat) :
    chunks.length = cs.length ∧ (∀ j < cs.length, Reach cs rs j) ∧
    (Window.spans before.length chunks).map Window.Span.stop = result.map (before.length+·) ∧
    Window.scan before.length 65536 (before ++ chunks.flatten ++ after) ⟨0,0⟩
      (Window.spans before.length chunks).reverse = chunks.reverse := by
  obtain ⟨idx,counts,e⟩ := Option.bind_eq_some_iff.mp ok
  split at e
  · rename_i h
    cases e
    exact ⟨h.1,(all v).mp h.2,Window.complete counts⟩
  contradiction

theorem tagged {items : List Marked.Item} {width total : Nat} {indexed : Bool}
    {offsets result : List Nat} (v : Depth.Valid (items.map Prod.fst))
    (well : ∀ x ∈ items, Marked.valid width x) (fit : width ≤ 4)
    (ok : preflight (items.map Prod.fst) rs total indexed offsets
      (items.map (Marked.wire width)) = some result)
    (before after : List Nat) :
    (∀ j < items.length, Reach (items.map Prod.fst) rs j) ∧
    Window.readItems width before after (items.map (Marked.wire width)) =
      items.reverse.map (fun t => some (t,[])) := by
  have h := (storage v ok before after).2.1
  exact ⟨by simpa using h,Window.records fit well⟩

variable {table : List Nat}

theorem links (ok : Graph.structural table cs = true) : Depth.Valid cs := by
  intro p hp j hj
  obtain ⟨c,i⟩ := p
  simp only [Graph.structural,Bool.and_eq_true,List.all_eq_true,Cells.forward,decide_eq_true_eq] at ok
  exact (ok.2 _ hp).1.2 _ hj

theorem ready (ok : Graph.structural table cs = true) (roots : Graph.rooted rs cs = true) :
    Fits cs.length (put (fun _ => 0) rs) ∧
    (walk cs rs = true ↔ ∀ j < cs.length, Reach cs rs j) := by
  simp only [Graph.rooted,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at roots
  exact ⟨owners roots.2, all (links ok)⟩

theorem accepted {chunks : List (List Nat)} {total : Nat} {indexed : Bool}
    {offsets result : List Nat} (v : Depth.Valid cs) :
    preflight cs rs total indexed offsets chunks = some result ↔
      Window.check total indexed 0 (chunks.map List.length) offsets = some result ∧
      chunks.length = cs.length ∧ ∀ j < cs.length, Reach cs rs j := by
  constructor
  · intro ok
    obtain ⟨_,counts,e⟩ := Option.bind_eq_some_iff.mp ok
    split at e
    · rename_i h
      cases e
      exact ⟨counts,h.1,(all v).mp h.2⟩
    contradiction
  rintro ⟨counts,len,reach⟩
  simp [preflight,counts,len,(all v).mpr reach]

theorem prepared {items : List Marked.Item} {width : Nat}
    (v : Depth.Valid (items.map Prod.fst))
    (well : ∀ x ∈ items, Marked.valid width x) (fit : width ≤ 4)
    (indexed : Bool) :
    let chunks := items.map (Marked.wire width)
    let lengths := chunks.map List.length
    let ends := Window.ends 0 lengths
    preflight (items.map Prod.fst) rs lengths.sum indexed
      (if indexed then ends else []) chunks = some ends ↔
      ∀ j < items.length, Reach (items.map Prod.fst) rs j := by
  dsimp only
  rw [accepted v]
  have b : Window.Bounded ((items.map (Marked.wire width)).map List.length) := by
    intro n h
    obtain ⟨_,a,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
    exact ⟨by simp [Marked.wire],Nat.le_trans (Window.bound fit (well x hx)) (by decide)⟩
  rw [Window.sufficient b (Nat.zero_add _)]
  simp

end Cells.Reached

#print axioms Cells.Reached.within
#print axioms Cells.Reached.allocation
#print axioms Cells.Reached.hit
#print axioms Cells.Reached.batch
#print axioms Cells.Reached.seed
#print axioms Cells.Reached.initial
#print axioms Cells.Reached.current
#print axioms Cells.Reached.advance
#print axioms Cells.Reached.suffix
#print axioms Cells.Reached.all
#print axioms Cells.Reached.refused
#print axioms Cells.Reached.empty
#print axioms Cells.Reached.stored
#print axioms Cells.Reached.fitted
#print axioms Cells.Reached.owners
#print axioms Cells.Reached.children
#print axioms Cells.Reached.firstAbsent
#print axioms Cells.Reached.earliest
#print axioms Cells.Reached.storage
#print axioms Cells.Reached.tagged
#print axioms Cells.Reached.links
#print axioms Cells.Reached.ready
#print axioms Cells.Reached.accepted
#print axioms Cells.Reached.prepared

namespace Cells.Recompute
open Roots Marked

def raw (items : List Item) := items.map Prod.fst

def load (hash : Hash) : Nat → List Item → Option (List Observation)
  | _, [] => some []
  | i, a::xs => do
    let tail ← load hash (i+1) xs
    let x := Derived.step hash (i+1) tail a.1
    if a.2 = [] ∨ a.2 = Special.entry x then some (x::tail) else none

def Agree (items : List Item) (obs : List Observation) :=
  ∀ (i : Nat) (a : Item) (x : Observation), items[i]? = some a → obs[i]? = some x → a.2 = [] ∨ a.2 = Special.entry x

variable {items : List Item} {obs : List Observation} {i w z limit : Nat}
  {a : Item} {x : Observation} {hash : Hash} {idx crc : Bool} {rs bs : List Nat}

theorem cons :
    Agree (a::items) (x::obs) ↔
      (a.2 = [] ∨ a.2 = Special.entry x) ∧ Agree items obs := by
  constructor
  · intro h
    exact ⟨h 0 _ _ rfl rfl,fun i b y => h (i+1) b y⟩
  rintro ⟨head,tail⟩ (_|j) b y hb hy
  · simp only [List.getElem?_cons_zero,Option.some.injEq] at hb hy
    subst b y
    exact head
  exact tail _ _ _ hb hy

theorem rebuild (hash : Hash) (i : Nat) (items : List Item) :
    load hash i items = some obs ↔
      obs = Derived.build hash i (raw items) ∧ Agree items obs := by
  induction items generalizing i obs with
  | nil =>
    simp [load,raw,Derived.build]
    intro e
    subst obs
    simp [Agree]
  | cons a items ih =>
    rw [load]
    constructor
    · intro h
      obtain ⟨tail,e,b⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,ok⟩ := (ih _).mp e
      dsimp only at b
      split at b
      · rename_i matchHead
        cases b
        exact ⟨rfl,cons.mpr ⟨matchHead,ok⟩⟩
      contradiction
    rintro ⟨rfl,ok⟩
    simp only [raw,List.map_cons,Derived.build,cons] at ok
    rw [(ih (i+1)).mpr ⟨rfl,ok.2⟩]
    simp [raw,Derived.build,ok.1]

theorem rejected (hash : Hash) (i : Nat) (items : List Item) :
    load hash i items = none ↔ ¬Agree items (Derived.build hash i (raw items)) := by
  constructor
  · intro bad ok
    rw [(rebuild hash i items).mpr ⟨rfl,ok⟩] at bad
    contradiction
  intro bad
  cases e : load hash i items with
  | none => rfl
  | some ys =>
    obtain ⟨rfl,ok⟩ := (rebuild _ _ _).mp e
    contradiction

theorem mismatch (h : items[i]? = some a)
    (e : (Derived.build hash 0 (raw items))[i]? = some x)
    (stored : a.2 ≠ []) (bad : a.2 ≠ Special.entry x) :
    load hash 0 items = none := by
  rw [rejected]
  intro ok
  exact bad ((ok _ _ _ h e).resolve_left stored)

theorem separated {y : Observation} (h : Special.good x) (g : Special.good y) :
    Special.entry x = Special.entry y ↔ x = y := by
  constructor
  · intro eq
    have digest := congrArg (List.take 32) eq
    have depth := congrArg (List.drop 32) eq
    have first (z : Observation) (ok : Special.good z) :
        (Special.entry z).take 32 = z.2 := by rw [Special.entry,←ok.2.1,List.take_left]
    have digestEq : x.2 = y.2 := by simpa only [first x h,first y g] using digest
    have depthEq : Special.depthBytes x = Special.depthBytes y := by
      simpa [Special.entry,digestEq,← g.2.1] using depth
    exact Prod.ext (Special.depthEq.mp depthEq) digestEq
  exact congrArg _

theorem slot (good : Special.valid obs) (e : obs[i]? = some x) :
    metadataOk (Special.table obs) a i = true ↔ a.2 = [] ∨ a.2 = Special.entry x := by
  have size := Special.size (good x (List.mem_of_getElem? e))
  obtain ⟨suffix,eq⟩ := Special.atSlot good e
  have grab : (Special.entry x ++ suffix).take 34 = Special.entry x := by
    rw [← size,List.take_left]
  simp [metadataOk,eq,grab]
  grind

theorem table (good : Special.valid obs) (len : obs.length = items.length) :
    items.zipIdx.all (fun (a,i) => metadataOk (Special.table obs) a i) = true ↔
      Agree items obs := by
  rw [List.all_eq_true]
  constructor
  · intro k i a x row entry
    have hx : (a,i) ∈ items.zipIdx := by
      obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp row
      exact List.mem_iff_getElem.mpr ⟨i,by simp [hi],by simp [e]⟩
    exact (slot good entry).mp (k _ hx)
  rintro h ⟨a,i⟩ hx
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hx
  simp at hj eq
  have hi : j < obs.length := by rwa [len]
  obtain ⟨rfl,rfl⟩ := eq
  exact (slot good (List.getElem?_eq_getElem hi)).mpr
    (h j items[j] obs[j] (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hi))

def observations (hash : Hash) (items : List Item) := Derived.build hash 0 (raw items)
def decode (hash : Hash) (idx crc : Bool) (w z : Nat) (bs : List Nat) := do
  let (roots,items) ← parse idx crc w z bs
  let obs ← load hash 0 items
  pure (roots,items,obs)

theorem accepted (p : parse idx crc w z bs = some (rs,items))
    (good : Special.valid (observations hash items)) :
    decode hash idx crc w z bs = some (rs,items,observations hash items) ↔
    checked idx crc w z (Special.table (observations hash items)) bs = some (rs,items) := by
  have len : (observations hash items).length = items.length := by
    simp [observations,Derived.size,raw]
  simp only [decode,checked,p,Option.bind_eq_bind,Option.bind_some]
  simp [Special.bytes good,len,Option.bind_eq_some_iff,rebuild,table good len]
  intro; rfl

theorem calculated (p : parse idx crc w z bs = some (rs,items))
    (digest : Derived.Digest hash) (v : Depth.Valid (raw items))
    (bound : Graph.suffixBound (raw items) 65535) :
    decode hash idx crc w z bs = some (rs,items,observations hash items) ↔
    checked idx crc w z (Special.table (observations hash items)) bs = some (rs,items) :=
  accepted p (Derived.fits digest v bound).valid

theorem canonical (p : parse idx crc w z bs = some (rs,items))
    (digest : Derived.Digest hash) (v : Depth.Valid (raw items))
    (bound : Graph.suffixBound (raw items) 65535)
    (ok : decode hash idx crc w z bs = some (rs,items,observations hash items)) :
    frame idx crc w z rs items = bs :=
  (Marked.accepted _ _ _ _ _ _ _ _ ((calculated p digest v bound).mp ok)).1

theorem mismatchAt (p : parse idx crc w z bs = some (rs,items))
    (row : items[i]? = some a) (e : (observations hash items)[i]? = some x)
    (stored : a.2 ≠ []) (bad : a.2 ≠ Special.entry x) :
    decode hash idx crc w z bs = none := by
  simp [decode,p,mismatch row e stored bad]

theorem inverse (p : parse idx crc w z bs = some (rs,items)) :
    decode hash idx crc w z bs = some (rs,items,obs) ↔
      obs = observations hash items ∧ Agree items obs := by
  simp [decode,p,Option.bind_eq_some_iff,rebuild,observations]

theorem arbitraryMarks {others : List Item} (same : raw items = raw others)
    (a : load hash 0 items = some obs) :
    load hash 0 others = some obs ↔ Agree others obs := by
  rw [rebuild,← same,← ((rebuild _ _ _).mp a).1]
  simp

def verified (hash : Hash) (rs : List Nat) (items : List Item) (limit : Nat) := do
  let obs ← load hash 0 items
  if obs.all Admit.good && Admit.allowed rs (raw items) obs limit then
    pure (rs.map (Admit.view obs))
  else none

theorem verifiedIff :
    verified hash rs items limit = some obs ↔
      Agree items (observations hash items) ∧
      Derived.admit hash rs (raw items) limit = some obs := by
  unfold verified
  cases e : load hash 0 items with
  | none => simp [observations,(rejected _ _ _).mp e]
  | some xs =>
    obtain ⟨rfl,ok⟩ := (rebuild _ _ _).mp e
    simp [Derived.admit,observations,ok]

theorem asserted {y : Observation} (h : items[i]? = some a)
    (e : (observations hash items)[i]? = some x)
    (stored : a.2 = Special.entry y) (actual : Special.good x) (claim : Special.good y)
    (bad : x ≠ y) : load hash 0 items = none := by
  apply mismatch h e
  · have := Special.size claim
    rw [stored]
    intro emp
    rw [emp] at this
    contradiction
  rw [stored,ne_eq,separated claim actual]
  exact Ne.symm bad

theorem components (ok : verified hash rs items limit = some obs) :
    Admit.Consistent hash (raw items) (observations hash items) ∧
    Admit.allowed rs (raw items) (observations hash items) limit = true ∧
    rs.map (Admit.view (observations hash items)) = obs := by
  have h := (verifiedIff.mp ok).2
  rw [Derived.checked] at h
  simp [observations,Admit.verifyIff,and_assoc] at *
  exact h

theorem proof {bs' : List Nat} (ok : verified hash rs items limit = some obs)
    (p : (⟨true,false,3::bs',[i]⟩ : Record) ∈ raw items) :
    bs' = Special.entry (Admit.view (observations hash items) i) := by
  obtain ⟨h,k,_⟩ := components ok
  exact Admit.proofAt h k p

theorem update {j : Nat} {bs' : List Nat} (ok : verified hash rs items limit = some obs)
    (p : (⟨true,false,4::bs',[i,j]⟩ : Record) ∈ raw items) :
    bs' = Special.fields [Admit.view (observations hash items) i,
      Admit.view (observations hash items) j] := by
  obtain ⟨h,k,_⟩ := components ok
  exact Admit.updateAt h k p

def file (hash : Hash) (idx crc : Bool) (w z limit : Nat) (bs : List Nat) := do
  let (roots,items) ← parse idx crc w z bs
  if Reached.walk (raw items) roots then verified hash roots items limit else none

theorem fileIff (p : parse idx crc w z bs = some (rs,items)) :
    file hash idx crc w z limit bs = some obs ↔
      (∀ j < items.length, Reindex.Reach (raw items) rs j) ∧
      Agree items (observations hash items) ∧ Derived.admit hash rs (raw items) limit = some obs := by
  by_cases v : Depth.Valid (raw items)
  · simp [file,p,Reached.all v,verifiedIff,show (raw items).length = items.length by simp [raw]]
  simp [file,p,verifiedIff,Derived.irregular hash v]

theorem restore (h : file hash idx crc w z limit bs = some obs) :
    ∃ rs items, frame idx crc w z rs items = bs ∧ Agree items (observations hash items) ∧
      rs.map (Admit.view (observations hash items)) = obs := by
  cases p : parse idx crc w z bs with
  | none => simp [file,p] at h
  | some pair =>
    obtain ⟨rs,items⟩ := pair
    obtain ⟨_,marks,ok⟩ := (fileIff p).mp h
    obtain ⟨cert,_,roots⟩ := components (verifiedIff.mpr ⟨marks,ok⟩)
    have parsed := (inverse p).mpr (show observations hash items = _ ∧ _ from ⟨rfl,marks⟩)
    exact ⟨rs,items,(Marked.accepted _ _ _ _ _ _ _ _
      ((accepted p cert.valid).mp parsed)).1,marks,roots⟩

theorem formats (fit : fits w z rs items) (idx crc : Bool) :
    file hash idx crc w z limit (frame idx crc w z rs items) = some obs ↔
      (∀ j < items.length, Reindex.Reach (raw items) rs j) ∧
      Agree items (observations hash items) ∧ Derived.admit hash rs (raw items) limit = some obs :=
  fileIff (Marked.roundtrip _ _ _ _ _ _ fit)

end Cells.Recompute

#print axioms Cells.Recompute.cons
#print axioms Cells.Recompute.rebuild
#print axioms Cells.Recompute.rejected
#print axioms Cells.Recompute.mismatch
#print axioms Cells.Recompute.separated
#print axioms Cells.Recompute.slot
#print axioms Cells.Recompute.table
#print axioms Cells.Recompute.accepted
#print axioms Cells.Recompute.calculated
#print axioms Cells.Recompute.canonical
#print axioms Cells.Recompute.mismatchAt
#print axioms Cells.Recompute.inverse
#print axioms Cells.Recompute.arbitraryMarks
#print axioms Cells.Recompute.verifiedIff
#print axioms Cells.Recompute.asserted
#print axioms Cells.Recompute.components
#print axioms Cells.Recompute.proof
#print axioms Cells.Recompute.update
#print axioms Cells.Recompute.fileIff
#print axioms Cells.Recompute.restore
#print axioms Cells.Recompute.formats

namespace Cells.Direct
open Envelope

structure Shape where
  update : Bool
  middle : Nat
  top : List Nat
  proof : List Nat
  library : List Nat

def width (u : Bool) := if u then 69 else 35

def Valid (x : Shape) :=
  x.top.length = width x.update ∧ x.proof.length = 35 ∧ x.library.length = 33

def tags (u : Bool) (m : Nat) :=
  [if u then 18 else 17,width u+1,17,36] ++
    (List.replicate m [1,128]).flatten ++ [16,34]

def edgeBytes (n : Nat) :=
  List.replicate (n/8) 255 ++ (if n%8 = 0 then [] else [256-2^(8-n%8)])

def layout (u : Bool) (m : Nat) :=
  tags u m ++ edgeBytes (m+2+u.toNat)

def body (x : Shape) := layout x.update x.middle ++
  (1 :: (x.top ++ (1 :: (x.proof ++ (1 :: x.library)))))

def plain (x : Shape) := headBytes [0] (x.middle+3) (body x)
def pack (x : Shape) := packet 1 (plain x).length (plain x)

def graph (x : Shape) : List Record :=
  ⟨true,false,x.top,if x.update then [1,1] else [1]⟩ ::
  ⟨true,false,x.proof,[2]⟩ ::
  ((List.range x.middle).map (fun i => ⟨false,false,[],[i+3]⟩)) ++
  [⟨true,false,x.library,[]⟩]

def field (n : Nat) : List Nat → Option (List Nat × List Nat)
  | 1::xs => if n ≤ xs.length then some (xs.take n,xs.drop n) else none
  | _ => none

def splitFields (u : Bool) (m : Nat) (xs : List Nat) : Option Shape := do
  let (a,rest) ← field (width u) xs
  let (b,tail) ← field 35 rest
  let (c,last) ← field 33 tail
  if last.isEmpty then some ⟨u,m,a,b,c⟩ else none

def project : Header → Option Shape
  | ([0],n,rest) => do
    let u := rest.head? == some 18
    let head := layout u (n-3)
    if n < 3 || rest.take head.length != head then none
    else splitFields u (n-3) (rest.drop head.length)
  | _ => none

def unpack (bs : List Nat) : Option Shape := do
  let .improved h ← openWith inflate bs | none
  project h

def read (hash : Roots.Hash) (bs : List Nat) := do
  let x ← unpack bs
  Derived.admit hash [0] (graph x) 1024

variable {x : Shape} {n m : Nat} {a b c rest bs : List Nat} {u : Bool}

theorem takeField (h : a.length = n) :
    field n (1::(a++rest)) = some (a,rest) := by
  subst n
  simp [field]

theorem fieldIff : field n bs = some (a,rest) ↔ a.length = n ∧ bs = 1::(a++rest) := by
  constructor
  · intro e
    unfold field at e
    split at e
    · split at e
      · cases e
        simp
        omega
      contradiction
    contradiction
  rintro ⟨h,rfl⟩
  exact takeField h

theorem splitOk (h : Valid x) :
    splitFields x.update x.middle (1::(x.top++(1::(x.proof++(1::x.library))))) = some x := by
  have final : field 33 (1::x.library) = some (x.library,[]) := by
    simpa using takeField (rest:=[]) h.2.2
  simp [splitFields,takeField h.1,takeField h.2.1,final]

theorem projectOk (h : Valid x) : project ([0],x.middle+3,body x) = some x := by
  have flag : ((body x).head? == some 18) = x.update := by
    cases x with
    | mk u m a b c => cases u <;> rfl
  simp only [project,flag,Nat.add_sub_cancel]
  simp [body,splitOk h]

theorem unpacked (ok : splitFields u m bs = some x) :
    Valid x ∧ x.update = u ∧ x.middle = m ∧
    bs = 1::(x.top++(1::(x.proof++(1::x.library)))) := by
  unfold splitFields at ok
  obtain ⟨⟨a,s⟩,e,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨b,t⟩,f,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨⟨c,last⟩,g,r⟩ := Option.bind_eq_some_iff.mp r
  dsimp only at r
  split at r
  · rename_i empty
    cases r
    obtain ⟨ha,eq⟩ := fieldIff.mp e
    obtain ⟨hb,rel⟩ := fieldIff.mp f
    obtain ⟨hc,fin⟩ := fieldIff.mp g
    simp only [List.isEmpty_iff] at empty
    exact ⟨⟨ha,hb,hc⟩,rfl,rfl,by simp [eq,rel,fin,empty]⟩
  contradiction

theorem inverse {h : Header} (ok : project h = some x) :
    Valid x ∧ h = ([0],x.middle+3,body x) := by
  unfold project at ok
  split at ok
  · rename_i n rest
    dsimp only at ok
    split at ok
    · contradiction
    rename_i flag
    simp at flag
    obtain ⟨v,tag,k,f⟩ := unpacked ok
    refine ⟨v,?_⟩
    rw [body,tag,k,Nat.sub_add_cancel flag.1,← f]
    have get := List.take_append_drop (layout (rest.head? == some 18) (n - 3)).length rest
    rw [flag.2] at get
    rw [get]
  contradiction

theorem metaLength (u : Bool) (m : Nat) : (tags u m).length = 6+2*m := by
  simp [tags]
  omega

theorem edgeLength (n : Nat) : (edgeBytes n).length = (n+7)/8 := by
  unfold edgeBytes
  split <;> simp <;> omega

theorem size (h : Valid x) :
    (plain x).length = 89+width x.update+2*x.middle+(x.middle+2+x.update.toNat+7)/8 := by
  simp only [plain,headBytes,List.length_append,Frame.emitLength,Frames.manyLength,
    body,layout,metaLength,edgeLength,List.length_cons,List.length_nil,h.1,h.2.1,h.2.2]
  omega

theorem domain (h : Valid x) (small : (plain x).length < 270) :
    Envelope.Fits (plain x).length [0] (x.middle+3) := by
  rw [size h] at *
  simp [Envelope.Fits]
  omega

theorem decode (h : Valid x) (small : (plain x).length < 270) :
    unpack (pack x) = some x := by
  have z : 0 < (plain x).length := by rw [size h];omega
  have head := parse (domain h small) (tail:=body x) rfl
  have tag := dispatch (mode:=1) (bound:=(plain x).length) (by omega) small
  simp [unpack,pack,tag,accept,z,show (plain x).length ≤ 65536 by omega,head,projectOk h]

theorem byteTail (h : Inverse.Bytes (literal bs)) : Inverse.Bytes bs := by
  unfold literal at h
  split at h <;> intro item hi <;> apply h <;> simp [hi]

theorem recover (wire : Inverse.Bytes bs) (ok : unpack bs = some x) :
    Valid x ∧ (plain x).length < 270 ∧ bs = pack x := by
  unfold unpack at ok
  obtain ⟨stage,t,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases stage with
  | baseline => contradiction
  | improved h =>
    obtain ⟨v,rfl⟩ := inverse ok
    cases bs with
    | nil => contradiction
    | cons mode raw =>
      have valid : Inverse.Bytes raw := fun b mem => wire _ (by simp [mem])
      obtain ⟨rfl,block,body,r,dec,_,good⟩ := exactSize inflate valid t
      obtain ⟨small,rfl⟩ := canonical dec
      have bytes : Inverse.Bytes (literal body) := by
        intro b mem
        apply valid
        rw [r]
        exact List.mem_append_right _ mem
      have eq : body = plain x := (extract (byteTail bytes) good).2
      exact ⟨v,eq ▸ small,by rw [r,eq];rfl⟩

theorem protocol (wire : Inverse.Bytes bs) :
    unpack bs = some x ↔ Valid x ∧ (plain x).length < 270 ∧ bs = pack x :=
  ⟨recover wire,fun ⟨h,small,e⟩ => e.symm ▸ decode h small⟩

theorem sizeIff (h : Valid x) :
    (plain x).length < 270 ↔ x.middle ≤ (if x.update then 52 else 68) := by
  rw [size h]
  cases x.update <;> simp [width] <;> omega

variable {hash : Roots.Hash} {roots : List Roots.Observation}

theorem admission (h : Valid x) (small : (plain x).length < 270) (hash : Roots.Hash) :
    read hash (pack x) = Derived.admit hash [0] (graph x) 1024 := by
  simp [read,decode h small]

def obs (hash : Roots.Hash) (x : Shape) := Derived.build hash 0 (graph x)

theorem success (ok : read hash bs = some roots) (e : unpack bs = some x) :
    Admit.Consistent hash (graph x) (obs hash x) ∧
    Admit.allowed [0] (graph x) (obs hash x) 1024 = true ∧
    roots = [Admit.view (obs hash x) 0] := by
  simp [read,e,Derived.checked,Admit.verifyIff] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2.symm⟩

theorem inner (ok : read hash bs = some roots) (e : unpack bs = some x)
    (tag : x.proof = 3::a) :
    a = Special.entry (Admit.view (obs hash x) 2) := by
  obtain ⟨v,k,_⟩ := success ok e
  exact Admit.proofAt v k (by simp [graph,tag])

theorem outer (ok : read hash bs = some roots) (e : unpack bs = some x)
    (u : x.update = false) (tag : x.top = 3::a) :
    a = Special.entry (Admit.view (obs hash x) 1) := by
  obtain ⟨v,k,_⟩ := success ok e
  exact Admit.proofAt v k (by simp [graph,tag,u])

theorem repeated (ok : read hash bs = some roots) (e : unpack bs = some x)
    (u : x.update = true) (tag : x.top = 4::a) :
    a = Special.fields [Admit.view (obs hash x) 1,Admit.view (obs hash x) 1] := by
  obtain ⟨v,k,_⟩ := success ok e
  exact Admit.updateAt v k (by simp [graph,tag,u])


def bits (byte : Nat) := (List.range 8).map fun i => byte.testBit (7-i)

theorem combineBits (i j : Nat) : List.replicate (i+j) true =
    List.replicate i true ++ List.replicate j true := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem fullEdges (n : Nat) :
    (List.replicate n 255).flatMap bits = List.replicate (8*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm,combineBits]
    rfl

theorem partialEdges (k : Nat) (small : k < 8) :
    (if k = 0 then [] else [256-2^(8-k)]).flatMap bits =
      List.replicate k true ++ List.replicate ((8-k)%8) false := by
  have h : ∀ i : Fin 8, (if i.val = 0 then [] else [256-2^(8-i.val)]).flatMap bits =
      List.replicate i.val true ++ List.replicate ((8-i.val)%8) false := by decide
  exact h ⟨k,small⟩

theorem allEdges (n : Nat) :
    (edgeBytes n).flatMap bits =
      List.replicate n true ++ List.replicate ((8-n%8)%8) false := by
  rw [edgeBytes,List.flatMap_append,fullEdges,partialEdges _ (by omega),
    ← List.append_assoc,← combineBits,show 8*(n/8)+n%8=n by omega]

theorem edgeCount (x : Shape) :
    ((graph x).map (fun c => c.refs.length)).sum = x.middle+2+x.update.toNat := by
  unfold graph
  have ones (ns : List Nat) : (ns.map (fun _ => 1)).sum = ns.length := by
    induction ns <;> simp [*,Nat.add_comm]
  cases x.update <;> simp [List.map_map,Function.comp_def,ones] <;> omega


theorem descriptor (h : Valid x) :
    (tags x.update x.middle).take 4 =
      [if x.update then 18 else 17,x.top.length+1,17,x.proof.length+1] ∧
    x.top.length = 1+34*(1+x.update.toNat) ∧ x.library.length+1 = 34 := by
  rw [h.1,h.2.1,h.2.2]
  cases x.update <;> exact ⟨rfl,rfl,rfl⟩

theorem directFlags (x : Shape) :
    let n := ((graph x).map (fun c => c.refs.length)).sum
    ((layout x.update x.middle).drop (tags x.update x.middle).length).flatMap bits =
      List.replicate n true ++ List.replicate ((8-n%8)%8) false := by
  simp [edgeCount,layout,allEdges]

end Cells.Direct

#print axioms Cells.Direct.takeField
#print axioms Cells.Direct.fieldIff
#print axioms Cells.Direct.splitOk
#print axioms Cells.Direct.projectOk
#print axioms Cells.Direct.unpacked
#print axioms Cells.Direct.inverse
#print axioms Cells.Direct.metaLength
#print axioms Cells.Direct.edgeLength
#print axioms Cells.Direct.size
#print axioms Cells.Direct.domain
#print axioms Cells.Direct.decode
#print axioms Cells.Direct.byteTail
#print axioms Cells.Direct.recover
#print axioms Cells.Direct.protocol
#print axioms Cells.Direct.sizeIff
#print axioms Cells.Direct.admission
#print axioms Cells.Direct.success
#print axioms Cells.Direct.inner
#print axioms Cells.Direct.outer
#print axioms Cells.Direct.repeated
#print axioms Cells.Direct.combineBits
#print axioms Cells.Direct.fullEdges
#print axioms Cells.Direct.partialEdges
#print axioms Cells.Direct.allEdges
#print axioms Cells.Direct.edgeCount
#print axioms Cells.Direct.descriptor
#print axioms Cells.Direct.directFlags

namespace Cells.Union
open Levels
open Roots (Observation Hash)

abbrev Child := Nat × List Observation

def mask : List Child → Nat
  | [] => 0
  | a::as => a.1 ||| mask as

def output (u : Bool) (xs : List Child) :=
  if u then mask xs / 2 else mask xs

def fits (xs : List Child) := ∀ a ∈ xs, a.1 < 8

def next (u : Bool) (i : Nat) := min 3 (i+u.toNat)

def lookup (xs : List Child) (i : Nat) := xs.map fun a => get a.1 a.2 i

variable {xs : List Child} {x : Child} {i k m : Nat} {u : Bool}

theorem bounded (ok : fits xs) : mask xs < 8 := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    exact Nat.or_lt_two_pow (n:=3) (ok a (by simp)) (ih (fun b h => ok b (by simp [h])))

theorem smaller (mem : x ∈ xs) : x.1 ||| mask xs = mask xs := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [mask]
    rcases List.mem_cons.mp mem with h|h
    · rw [h,← Nat.or_assoc,Nat.or_self]
    rw [← Nat.or_assoc,Nat.or_comm x.1 a.1,Nat.or_assoc,ih h]

theorem parent (ok : fits xs) (u : Bool) : output u xs < 8 := by
  have := bounded ok
  cases u <;> simp [output] <;> omega

theorem subsetSlots (hm : m < 8) (hk : k < 8) (h : k ||| m = m)
    (hi : i ≤ 3) (u : Bool) :
    let p := if u then m/2 else m
    slot k (next u (low p i)) = slot k (next u i) ∧
    slot k (next u (high p i)) = slot k (next u i) := by
  have test : ∀ a b : Fin 8, a.val ||| b.val = b.val →
      ∀ j : Fin 4, ∀ shift : Bool,
      let o := if shift then b.val/2 else b.val
      slot a.val (next shift (low o j.val)) = slot a.val (next shift j.val) ∧
      slot a.val (next shift (high o j.val)) = slot a.val (next shift j.val) := by decide
  exact test ⟨k,hk⟩ ⟨m,hm⟩ h ⟨i,by omega⟩ u

theorem levels (ok : fits xs) (hi : i ≤ 3) (u : Bool) :
    lookup xs (next u (low (output u xs) i)) = lookup xs (next u i) ∧
    lookup xs (next u (high (output u xs) i)) = lookup xs (next u i) := by
  have same := fun x h => subsetSlots (bounded ok) (ok x h) (smaller h) hi u
  constructor
  · apply List.map_congr_left
    intro x h
    simp only [Levels.get,output,(same x h).1]
  apply List.map_congr_left
  intro x h
  simp only [Levels.get,output,(same x h).2]

def payloadAt (u : Bool) (plain : List Nat) (xs : List Child) :=
  if u then 4::Special.fields (lookup xs 0) else plain

def representation (u : Bool) (xs : List Child) (plain : List Nat) (d2 i : Nat)
    (prev : Option (List Nat)) :=
  [8*u.toNat + xs.length + 32*(output u xs % 2^i),d2] ++ prev.getD (payloadAt u plain xs)

def depths (ys : List Observation) := ys.flatMap Special.depthBytes
def digests (ys : List Observation) := ys.flatMap Prod.snd
def step (hash : Hash) (u : Bool) (xs : List Child) (plain : List Nat) (d2 i : Nat)
    (prev : Option (List Nat)) : Observation :=
  let ys := lookup xs (next u i)
  (Admit.height ys, hash (representation u xs plain d2 i prev ++ depths ys ++ digests ys))

def observe (hash : Hash) (u : Bool) (xs : List Child) (plain : List Nat) (d2 : Nat) :=
  sweep (step hash u xs plain d2) (lower (output u xs)) none

variable {hash : Hash} {plain : List Nat} {d2 : Nat}

theorem sameStep (ok : fits xs) (hi : i ≤ 3) (prev : Option (List Nat)) :
    step hash u xs plain d2 (low (output u xs) i) prev =
    step hash u xs plain d2 (high (output u xs) i) prev := by
  have m := (endpoints (parent ok u) hi).bits
  obtain ⟨a,b⟩ := levels ok hi u
  simp only [step,representation,m,a,b]

theorem sweepEq (ok : fits xs) (indices : List Nat) (h : ∀ i ∈ indices, i ≤ 3)
    (prev : Option (List Nat)) :
    sweep (fun i => step hash u xs plain d2 (low (output u xs) i)) indices prev =
    sweep (fun i => step hash u xs plain d2 (high (output u xs) i)) indices prev := by
  induction indices generalizing prev with
  | nil => rfl
  | cons i is ih =>
    simp only [sweep,sameStep ok (h i (by simp)),ih (fun j hj => h j (by simp [hj]))]

theorem agreement (ok : fits xs) :
    observe hash u xs plain d2 =
      sweep (step hash u xs plain d2) (upper (output u xs)) none := by
  have e := enumerate (parent ok u)
  have b : ∀ i ∈ lower (output u xs), i ≤ 3 := by
    intro i hi
    have := List.mem_range.mp (List.mem_filter.mp hi).1
    omega
  have lo := reindex (step hash u xs plain d2) (lower (output u xs)) none (g:=low (output u xs))
  have hi := reindex (step hash u xs plain d2) (lower (output u xs)) none (g:=high (output u xs))
  rw [e.1] at lo
  rw [e.2] at hi
  exact lo.trans ((sweepEq ok _ b none).trans hi.symm)

theorem size (ok : fits xs) :
    (observe hash u xs plain d2).length = count (output u xs) + 1 := by
  rw [observe,Levels.size,(lengths (parent ok u)).1]

theorem height (ok : fits xs) (hi : i ≤ 3) :
    (Levels.get (output u xs) (observe hash u xs plain d2) i).1 =
    Admit.height (lookup xs (next u i)) := by
  have m := parent ok u
  have b := (endpoints m hi).index
  have a : slot (output u xs) i < (lower (output u xs)).length := by
    rw [(lengths m).1]
    omega
  have e : (lower (output u xs))[slot (output u xs) i]? = some (low (output u xs) i) := by
    simp [low,a]
  obtain ⟨prev,h⟩ := sweepAt (step hash u xs plain d2) _ none e
  unfold Levels.get atSlot observe
  rw [h]
  simp only [Option.getD_some,step,(levels ok hi u).1]

theorem limit (ok : fits xs) (hi : i ≤ 3) (b : Nat) :
    (Levels.get (output u xs) (observe hash u xs plain d2) i).1 ≤ b ↔
      ∀ c ∈ xs, (Levels.get c.1 c.2 (next u i)).1 < b := by
  rw [height ok hi,Admit.height,Depth.foldBound]
  simp [lookup,Nat.lt_iff_add_one_le]
  grind

theorem largest (ok : fits xs) :
    (Levels.get (output u xs) (observe hash u xs plain d2) 3).1 =
    Admit.height (lookup xs 3) := by
  rw [height ok (by decide),next]
  simp

theorem maskUpdate (a b : Child) :
    output true [a,b] = (a.1 ||| b.1)/2 := by simp [output,mask]

theorem childFields (a b : Child) (bs : List Nat) :
    payloadAt true bs [a,b] =
      4::Special.fields [atSlot a.2 0,atSlot b.2 0] := by rfl

theorem after (ok : fits xs) (n : Nat) (hi : i ≤ 3) :
    let q := chain hash n (output u xs) (observe hash u xs plain d2)
    (Levels.get q.1 q.2 i).1 =
      Admit.height (lookup xs (min 3 (i+n+u.toNat))) + n := by
  dsimp only
  rw [chainDepth hash (parent ok u) hi,height ok (by omega),next]
  rw [show min 3 (min 3 (i+n)+u.toNat) = min 3 (i+n+u.toNat) by omega]

def wrappers (p : Nat) := if p = 0 then 0 else Levels.height p

theorem stripped (ok : fits xs) (u : Bool) :
    let p := output u xs
    (chain hash (wrappers p) p (observe hash u xs plain d2)).1 = 0 := by
  dsimp only
  rw [Levels.mask]
  unfold wrappers
  split
  · rename_i h
    simp [h]
  exact (top (parent ok u)).2

theorem complete (ok : fits xs) (n b : Nat) :
    accepted hash b n (output u xs) (observe hash u xs plain d2) = true ↔
      ∀ k ≤ n, ∀ i ≤ 3, k ≤ b ∧ ∀ c ∈ xs,
        (Levels.get c.1 c.2 (min 3 (i+k+u.toNat))).1 + k < b := by
  rw [allLayers hash (parent ok u)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have eq := limit (u:=u) (i:=min 3 (i+k)) (hash:=hash) (plain:=plain)
    (d2:=d2) ok (by omega) (b-k)
  rw [next,show min 3 (min 3 (i+k)+u.toNat) = min 3 (i+k+u.toNat) by omega] at eq
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    intro c hc
    have := eq.mp (by omega) c hc
    omega
  rintro ⟨room,good⟩
  have := eq.mpr (fun c hc => by have := good c hc;omega)
  omega

theorem costIndependent (a b : Hash) (ok : fits xs) (n bound : Nat) :
    accepted a bound n (output u xs) (observe a u xs plain d2) =
    accepted b bound n (output u xs) (observe b u xs plain d2) := by
  rw [Bool.eq_iff_iff,complete ok,complete ok]


theorem ordinary (xs : List Child) (i d : Nat) (plain : List Nat) :
    representation false xs plain d i none =
      [xs.length+32*(mask xs%2^i),d] ++ plain := by
  simp [representation,output,payloadAt]

theorem initial (a b : Child) (plain : List Nat) :
    representation true [a,b] plain 138 0 none =
      [10,138,4] ++ Special.fields [atSlot a.2 0,atSlot b.2 0] := by
  simp [representation,childFields,Nat.mod_one]

theorem subsequent (xs : List Child) (i d : Nat) (prior : List Nat) :
    representation u xs plain d i (some prior) =
      [8*u.toNat+xs.length+32*(output u xs % 2^i),d] ++ prior := rfl

theorem roleOrder (hash : Hash) (a b : Child) (i : Nat) (prev : Option (List Nat)) :
    let left := Levels.get a.1 a.2 (min 3 (i+1))
    let right := Levels.get b.1 b.2 (min 3 (i+1))
    step hash true [a,b] plain 138 i prev =
      (max (left.1+1) (right.1+1), hash
        (representation true [a,b] plain 138 i prev ++ Special.depthBytes left ++
          Special.depthBytes right ++ left.2 ++ right.2)) := by
  simp [step,lookup,next,Admit.height,depths,digests,List.append_assoc]

theorem volume (ys : List Observation) (h : Special.valid ys) :
    (depths ys).length + (digests ys).length = 34*ys.length := by
  unfold depths digests
  rw [Nat.add_comm,←List.length_append]
  exact Levels.extent h

theorem buffer (ok : xs.length ≤ 4)
    (ys : List Observation) (h : Special.valid ys) (same : ys.length = xs.length)
    {prev : Option (List Nat)} (room : (prev.getD (payloadAt u plain xs)).length ≤ 128) :
    (representation u xs plain d2 i prev ++ depths ys ++ digests ys).length ≤ 266 := by
  have := volume ys h
  simp only [representation,List.length_append,List.length_cons,List.length_nil]
  omega

end Cells.Union

#print axioms Cells.Union.bounded
#print axioms Cells.Union.smaller
#print axioms Cells.Union.parent
#print axioms Cells.Union.subsetSlots
#print axioms Cells.Union.levels
#print axioms Cells.Union.sameStep
#print axioms Cells.Union.sweepEq
#print axioms Cells.Union.agreement
#print axioms Cells.Union.size
#print axioms Cells.Union.height
#print axioms Cells.Union.limit
#print axioms Cells.Union.largest
#print axioms Cells.Union.maskUpdate
#print axioms Cells.Union.childFields
#print axioms Cells.Union.after
#print axioms Cells.Union.stripped
#print axioms Cells.Union.complete
#print axioms Cells.Union.costIndependent
#print axioms Cells.Union.ordinary
#print axioms Cells.Union.initial
#print axioms Cells.Union.subsequent
#print axioms Cells.Union.roleOrder
#print axioms Cells.Union.volume
#print axioms Cells.Union.buffer

namespace Cells.Layered
open Roots (Observation Hash)
open Cells.Union (Child)

inductive Kind where
  | branch (stored : List Observation)
  | proof
  | update
  | ordinary
  | library

structure Wire where
  kind : Kind
  tag : Nat
  d2 : Nat
  payload : List Nat
  refs : List Nat
  stored : List Nat

-- Descriptors and completion bits are checked before this projection.
def layout (row : Wire) (xs : List Child) : Bool :=
  let n := xs.length
  match row.kind with
  | .branch fields =>
    (n == 0 && row.tag > 0 && fields.length == Levels.count row.tag &&
      fields.all Admit.good && row.payload == Levels.fields row.tag fields)
  | .proof =>
    match xs with
    | [a] => row.tag == a.1/2 && row.payload == Levels.payload a.2
    | _ => false
  | .update =>
    n == 2 && row.tag == Union.output true xs && row.payload == Union.payloadAt true [] xs
  | .library => n == 0 && row.tag == 0 && row.payload.length == 33 && row.payload.head? == some 2
  | .ordinary => n ≤ 4 && row.tag == Union.mask xs

def make (hash : Hash) (back : Bool) (row : Wire) (xs : List Child) : List Observation :=
  let other := fun u =>
    let f := Union.step hash u xs row.payload row.d2
    Levels.sweep f (if back then Levels.upper row.tag else Levels.lower row.tag) none
  match row.kind with
  | .branch fields => Levels.anchor hash row.tag fields
  | .proof =>
    match xs with
    | [a] => if back then Levels.sweep (Levels.back hash a.1 a.2) (Levels.upper row.tag) none
             else Levels.sweep (Levels.front hash a.1 a.2) (Levels.lower row.tag) none
    | _ => []
  | .update => other true
  | .ordinary => other false
  | .library => [(0,hash ([8,66] ++ row.payload))]

def step (hash : Hash) (back : Bool) (limit : Nat) (row : Wire) (xs : List Child) :
    Option Child :=
  if row.tag < 8 && xs.all (fun x => x.1 < 8) && layout row xs then
    let result := make hash back row xs
    if result.length == Levels.count row.tag + 1 && result.all Admit.good &&
        (row.stored.isEmpty || row.stored == Special.fields result) &&
        Levels.within row.tag result limit then some (row.tag,result) else none
  else none

variable {row : Wire} {xs : List Child} {hash : Hash} {limit : Nat}

theorem sameRow (fit : Union.fits xs) (ok : layout row xs) :
    make hash false row xs = make hash true row xs := by
  cases h : row.kind with
  | branch => simp [make,h]
  | library => simp [make,h]
  | ordinary =>
    simp [layout,h] at ok
    have q := Union.agreement (hash:=hash) (u:=false) (plain:=row.payload) (d2:=row.d2) fit
    simpa [make,h,ok.2,Union.observe,Union.output] using q
  | update =>
    simp [layout,h] at ok
    have q := Union.agreement (hash:=hash) (u:=true) (plain:=row.payload) (d2:=row.d2) fit
    simpa [make,h,ok.1.2,Union.observe] using q
  | proof =>
    simp only [layout,h] at ok
    split at ok
    · rename_i a
      have bound := fit a (by simp)
      simp at ok
      simpa [make,h,ok.1] using Levels.agreement hash bound a.2
    contradiction

theorem sameStep :
    step hash false limit row xs = step hash true limit row xs := by
  unfold step
  split
  · rename_i h
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    rw [sameRow h.1.2 h.2]
  rfl

def children (base : Nat) (suffix : List Child) (refs : List Nat) :=
  refs.mapM fun i => if i < base then none else suffix[i-base]?

def build (hash : Hash) (back : Bool) (limit : Nat) : Nat → List Wire → Option (List Child)
  | _, [] => some []
  | i,c::cs => do
    let ys ← build hash back limit (i+1) cs
    let links ← children (i+1) ys c.refs
    let x ← step hash back limit c links
    pure (x::ys)

variable {base i : Nat} {back : Bool} {ys : List Child} {c : Wire} {cs : List Wire}
  {indices rs : List Nat} {x : Child}

theorem agree (hash : Hash) (limit base : Nat) (cs : List Wire) :
    build hash false limit base cs = build hash true limit base cs := by
  induction cs generalizing base with
  | nil => rfl
  | cons a as ih => simp only [build,ih,sameStep]

theorem rowInfo (ok : step hash back limit row xs = some x) :
    row.tag < 8 ∧ layout row xs = true ∧ x.1 = row.tag ∧
    x.2 = make hash back row xs ∧ x.2.length = Levels.count row.tag + 1 ∧
    Special.valid x.2 ∧ (row.stored = [] ∨ row.stored = Special.fields x.2) ∧
    ∀ j ≤ 3, (Levels.get x.1 x.2 j).1 ≤ limit := by
  unfold step at ok
  split at ok
  · rename_i h
    dsimp only at ok
    split at ok
    · rename_i q
      cases ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      simp only [Bool.and_eq_true,Levels.within,List.all_eq_true,beq_iff_eq,Admit.goodIff,
        Bool.or_eq_true,List.isEmpty_iff,List.mem_range,decide_eq_true_eq] at q
      exact ⟨h.1.1,h.2,rfl,rfl,q.1.1.1,q.1.1.2,q.1.2,fun j hj => q.2 j (by omega)⟩
    contradiction
  contradiction

theorem linkIff :
    children base xs indices = some ys ↔
      (∀ j ∈ indices,base ≤ j ∧ j < base+xs.length) ∧
      ys = indices.map fun j => xs[j-base]?.getD (0,[]) := by
  induction indices generalizing ys with
  | nil => simp [children,eq_comm]
  | cons j js ih =>
    unfold children
    rw [List.mapM_cons]
    change (do let y ← (if j < base then none else xs[j-base]?)
               let tail ← children base xs js
               pure (y::tail)) = _ ↔ _
    by_cases a : j < base
    · simp [a,Nat.not_le_of_lt a]
    by_cases b : j-base < xs.length
    · simp [a,b,Option.bind_eq_some_iff,ih,Nat.le_of_not_lt a,show j < base+xs.length by omega]
      grind
    simp [a,List.getElem?_eq_none (Nat.le_of_not_lt b),show ¬j < base+xs.length by omega]

theorem size (ok : build hash back limit base cs = some xs) : xs.length = cs.length := by
  induction cs generalizing base xs with
  | nil => simp [build] at ok; simp [ok]
  | cons c cs ih =>
    rw [build] at ok
    obtain ⟨tail,e,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp [ih e]

theorem atRow (ok : build hash back limit base cs = some xs) (cell : cs[i]? = some c) :
    ∃ v links, xs[i]? = some v ∧ children (base+i+1) (xs.drop (i+1)) c.refs = some links ∧
      step hash back limit c links = some v := by
  induction cs generalizing base xs i with
  | nil => simp at cell
  | cons a tail ih =>
    rw [build] at ok
    obtain ⟨rest,e,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨links,f,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨v,g,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    cases i with
    | zero =>
      simp at cell
      subst c
      exact ⟨v,links,rfl,by simpa using f,g⟩
    | succ i =>
      simpa [show base+i.succ+1=base+1+i+1 by omega] using ih e (i:=i) (by simpa using cell)

def lookup (xs : List Child) (indices : List Nat) : List Child :=
  indices.map fun j => xs[j]?.getD (0,[])

theorem exactSlot (ok : build hash back limit 0 cs = some xs) (cell : cs[i]? = some c) :
    (∀ j ∈ c.refs,i < j ∧ j < cs.length) ∧
    step hash back limit c (lookup xs c.refs) = xs[i]? := by
  obtain ⟨v,links,entry,link,result⟩ := atRow ok cell
  obtain ⟨bounds,rfl⟩ := linkIff.mp link
  have hi := List.getElem?_eq_some_iff.mp entry |>.choose
  simp only [Nat.zero_add,List.length_drop] at bounds result
  constructor
  · intro j hj
    specialize bounds j hj
    have z := size ok
    omega
  rw [entry,← result]
  unfold lookup
  congr 1
  apply List.map_congr_left
  intro j hj
  specialize bounds j hj
  simp [List.getElem?_drop,Nat.add_sub_of_le bounds.1]

theorem checked (ok : build hash back limit 0 cs = some xs) (cell : cs[i]? = some c)
    (entry : xs[i]? = some x) :
    x.2 = make hash back c (lookup xs c.refs) ∧
    (c.stored = [] ∨ c.stored = Special.fields x.2) ∧
    ∀ j ≤ 3, (Levels.get x.1 x.2 j).1 ≤ limit := by
  obtain ⟨_,_,_,a,_,_,b,d⟩ := rowInfo ((exactSlot ok cell).2.trans entry)
  exact ⟨a,b,d⟩

def roots (hash : Hash) (back : Bool) (limit : Nat) (cs : List Wire) (rs : List Nat) := do
  let table ← build hash back limit 0 cs
  let out ← children 0 table rs
  if !rs.isEmpty && out.all (fun v => v.1 == 0) then some out else none

theorem rootAgreement :
    roots hash false limit cs rs = roots hash true limit cs rs := by
  simp only [roots,agree]

theorem rootInfo (ok : roots hash back limit cs rs = some ys) :
    ∃ table, build hash back limit 0 cs = some table ∧
      ys = lookup table rs ∧ (∀ j ∈ rs, j < cs.length) ∧
      rs ≠ [] ∧ (∀ y ∈ ys,y.1 = 0) := by
  obtain ⟨table,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,j,e⟩ := Option.bind_eq_some_iff.mp rest
  split at e
  · rename_i f
    cases e
    simp [List.all_eq_true] at f
    simp [linkIff,size h] at j
    exact ⟨table,h,j.2,j.1,f.1,fun y hy => f.2 y.1 y.2 hy⟩
  contradiction

abbrev Item := Record × Nat × List Nat
def width (m : Nat) := 34*(Levels.count m + 1)
def valid (w : Nat) (x : Item) := Wide.valid w x.1 ∧ x.2.1 < 8 ∧
  (x.2.2 = [] ∨ x.2.2.length = width x.2.1)

def wire (w : Nat) (x : Item) :=
  let c := x.1
  let a := 32*x.2.1 + (if x.2.2.isEmpty then 0 else 16) + (c.special.toNat*8 + c.refs.length)
  a :: (2*c.payload.length-c.odd.toNat) :: (x.2.2 ++ (c.payload ++ Wide.many w c.refs))

def read (w : Nat) : List Nat → Option (Item × List Nat)
  | a::b::tail => do
    let n := if a%32 < 16 then 0 else width (a/32)
    if a ≥ 256 ∨ tail.length < n then none else
    let (c,rest) ← Wide.read w (a%16::b::tail.drop n)
    pure ((c,a/32,tail.take n),rest)
  | _ => none

theorem record (w : Nat) (x : Item) (tail : List Nat) (ok : valid w x) :
    read w (wire w x ++ tail) = some (x,tail) := by
  obtain ⟨c,m,stored⟩ := x
  obtain ⟨h,b,hs⟩ := ok
  change m < 8 at b
  let a := 32*m + (if stored.isEmpty then 0 else 16) + (c.special.toNat*8 + c.refs.length)
  have bound : c.special.toNat*8 + c.refs.length < 16 := by
    have z : c.refs.length ≤ 4 := h.1.1
    cases c.special <;> simp <;> omega
  have facts : a < 256 ∧ a/32 = m ∧ a%16 = c.special.toNat*8 + c.refs.length ∧
      (if a%32 < 16 then 0 else width (a/32)) = stored.length := by
    rcases hs with empty | len
    · change stored = [] at empty
      simp [a,empty]
      omega
    · change stored.length = width m at len
      have ne : stored.isEmpty = false := by simp; intro e; simp [width,e] at len
      simp only [a,ne,Bool.false_eq_true,ite_false]
      split
      · omega
      rw [show (32*m+16+(c.special.toNat*8+c.refs.length))/32=m by omega]
      exact ⟨by omega,by omega,by omega,len.symm⟩
  obtain ⟨small,mask,low,count⟩ := facts
  have raw := Wide.record w c tail h
  simp only [Wide.wire,List.cons_append,List.append_assoc] at raw
  dsimp only [a] at count small mask low
  simp only [wire,List.cons_append,List.append_assoc,read,count]
  simp only [mask,low,Nat.not_le.mpr small,
    List.length_append,Nat.not_lt.mpr (Nat.le_add_right _ _),or_self,ite_false,List.drop_left,
    List.take_left,raw]
  rfl

open Wide (consume takeMany emit many sequence word manySize)
def scan (w : Nat) : Nat → List Nat → Option (List Item × List Nat)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (c,rest) ← read w bs
    let (cs,tail) ← scan w n rest
    pure (c::cs,tail)

theorem records (w : Nat) (cs : List Item) (tail : List Nat) (ok : ∀ c ∈ cs, valid w c) :
    scan w cs.length (cs.flatMap (wire w) ++ tail) = some (cs,tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at ok
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,scan]
    rw [record w c _ ok.1]
    simp [ih ok.2]

def fits (w z : Nat) (roots : List Nat) (cs : List Item) : Prop :=
  0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 ∧ cs.length < 256^w ∧ roots.length < 256^w ∧
  (cs.flatMap (wire w)).length < 256^z ∧ (∀ x ∈ roots, x < 256^w) ∧
  (∀ c ∈ cs, valid w c)

theorem minSize (w : Nat) (cs : List Item) :
    2*cs.length ≤ (cs.flatMap (wire w)).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have : 2 ≤ (wire w c).length := by simp [wire]
    omega

def entries (cache : Bool) (w : Nat) (refs : List Nat) (i pos : Nat) : List Item → List Nat
  | [] => []
  | x::xs =>
    let next := pos + (wire w x).length
    (if cache then 2*next + (decide (refs.count i > 1)).toNat else next) ::
      entries cache w refs (i+1) next xs

def tableBytes (cache : Bool) (w z : Nat) (rs : List Nat) (cells : List Item) :=
  many z (entries cache w (rs ++ cells.flatMap (fun c => c.1.refs)) 0 0 cells)

theorem indexLength (cache : Bool) (w z : Nat) (rs : List Nat) (cells : List Item) :
    (tableBytes cache w z rs cells).length = cells.length*z := by
  have len (refs : List Nat) (i pos : Nat) : (entries cache w refs i pos cells).length = cells.length := by
    induction cells generalizing i pos with
    | nil => rfl
    | cons x xs ih => simp [entries,ih]
  rw [tableBytes,Frames.manyLength,len]

def frame (idx crc cache : Bool) (w z : Nat) (roots : List Nat) (cs : List Item) :=
  let body := cs.flatMap (wire w)
  let index := if idx then tableBytes cache w z roots cs else []
  let raw := [181,238,156,114,Frame.flag idx crc w + cache.toNat*32,z] ++ (emit w cs.length ++
    (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
      (many w roots ++ (index ++ body))))))
  if crc then raw ++ Frame.checksum raw else raw

-- Decode counts and body, then compare the regenerated envelope including
-- every index entry and checksum byte. Check sizes before traversing lists.
def candidate (idx : Bool) (w z : Nat) (raw : List Nat) : Option (List Nat × List Item) := do
  let (n,b) ← consume w (raw.drop 6)
  let (r,b) ← consume w b
  let (_,b) ← consume w b
  let (size,b) ← consume z b
  if r > b.length then none else
    let (roots,b) ← takeMany w r b
    let data := b.drop (if idx then n*z else 0)
    if n > data.length/2 then none else
      let (cs,rest) ← scan w n data
      if data.length = size + rest.length then some (roots,cs) else none

def parse (idx crc cache : Bool) (w z : Nat) (raw : List Nat) :=
  match candidate idx w z raw with
  | some (roots,cs) => if frame idx crc cache w z roots cs = raw then some (roots,cs) else none
  | none => none

theorem exactFrame (idx crc cache : Bool) (w z : Nat) (raw roots : List Nat) (cs : List Item)
    (ok : parse idx crc cache w z raw = some (roots,cs)) :
    frame idx crc cache w z roots cs = raw := by
  unfold parse at ok
  split at ok
  · split at ok
    · simp at ok; obtain ⟨rfl,rfl⟩ := ok; assumption
    · contradiction
  · contradiction

theorem readBody (idx cache : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (flags : Nat) (tail : List Nat) (ok : fits w z roots cs) :
    let body := cs.flatMap (wire w)
    let table := if idx then tableBytes cache w z roots cs else []
    let raw := [181,238,156,114,flags,z] ++ (emit w cs.length ++ (emit w roots.length ++
      (emit w 0 ++ (emit z body.length ++ (many w roots ++ (table ++ (body ++ tail)))))))
    candidate idx w z raw = some (roots,cs) := by
  obtain ⟨p,_,_,_,n,r,size,rf,cf⟩ := ok
  have zero : 0 < 256^w := by omega
  have a := manySize w roots p
  have b := minSize w cs
  have h2 : ¬ cs.length > ((cs.flatMap (wire w)).length + tail.length) / 2 := by omega
  have drop : ∀ t xs : List Nat, List.drop t.length (t ++ xs) = xs := by simp
  cases idx <;> simp [-List.length_flatMap,-List.append_assoc,candidate,word _ _ n,
    word _ _ r,word _ _ zero,word _ _ size,sequence w roots _ rf,
    records w cs tail cf,h2,← indexLength cache w z roots cs,drop]
  all_goals omega

theorem roundtrip (idx crc cache : Bool) (w z : Nat) (roots : List Nat) (cs : List Item)
    (ok : fits w z roots cs) :
    parse idx crc cache w z (frame idx crc cache w z roots cs) = some (roots,cs) := by
  have h : candidate idx w z (frame idx crc cache w z roots cs) = some (roots,cs) := by
    let body := cs.flatMap (wire w)
    let index := if idx then tableBytes cache w z roots cs else []
    let tagged := [181,238,156,114,Frame.flag idx true w + cache.toNat*32,z] ++ (emit w cs.length ++
      (emit w roots.length ++ (emit w 0 ++ (emit z body.length ++
        (many w roots ++ (index ++ body))))))
    cases crc
    · simpa only [frame,Bool.false_eq_true,ite_false,List.append_nil] using
        readBody idx cache w z roots cs (Frame.flag idx false w + cache.toNat*32) [] ok
    · simpa only [frame,ite_true,List.append_assoc] using
        readBody idx cache w z roots cs (Frame.flag idx true w + cache.toNat*32) (Frame.checksum tagged) ok
  simp [parse,h]


def values (m : Nat) (bs : List Nat) : List Observation :=
  let n := Levels.count m
  (List.range n).map fun i =>
    (bs[32*n+2*i]?.getD 0 * 256 + bs[32*n+2*i+1]?.getD 0,(bs.drop (32*i)).take 32)

def project (x : Item) : Option Wire := do
  let (c,m,s) := x
  if !Graph.complete c then none else
  let k ← if !c.special then some Kind.ordinary else if c.odd then none else
    match c.payload with
    | 1::_::data => some (.branch (values m data))
    | 2::_ => some .library
    | 3::_ => some .proof
    | 4::_ => some .update
    | _ => none
  pure ⟨k,m,2*c.payload.length-c.odd.toNat,c.payload,c.refs,s⟩

def load (hash : Hash) (back : Bool) (limit : Nat) (idx crc cache : Bool) (w z : Nat)
    (raw : List Nat) := do
  let (rs,items) ← parse idx crc cache w z raw
  if cache && !idx || w == 0 || w > 4 || z == 0 || z > 8 ||
      (idx && !(entries cache w (rs ++ items.flatMap (fun (x : Item) => x.1.refs)) 0 0 items).all
        (· < 256^z)) then none else
  let cells ← items.mapM project
  roots hash back limit cells rs

variable {w z : Nat} {idx crc cache : Bool} {raw : List Nat} {items : List Item}

theorem fullAgreement :
    load hash false limit idx crc cache w z raw = load hash true limit idx crc cache w z raw := by
  simp only [load,rootAgreement]

theorem readExact (ok : load hash back limit idx crc cache w z raw = some ys) :
    ∃ rs items cells, frame idx crc cache w z rs items = raw ∧
      items.mapM project = some cells ∧ roots hash back limit cells rs = some ys := by
  obtain ⟨⟨starts,rows⟩,h,e⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at e
  split at e
  · contradiction
  obtain ⟨cells,a,b⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨starts,rows,cells,exactFrame _ _ _ _ _ _ _ _ h,a,b⟩

theorem accepted (fit : fits w z rs items) (mode : cache = true → idx = true)
    (room : idx = true → ∀ x ∈ entries cache w (rs ++ items.flatMap (fun (x : Item) => x.1.refs)) 0 0 items,
      x < 256^z) (graph : items.mapM project = some cs) :
    load hash back limit idx crc cache w z (frame idx crc cache w z rs items) =
      roots hash back limit cs rs := by
  have h := roundtrip idx crc cache w z rs items fit
  obtain ⟨a,b,d,e,_⟩ := fit
  have hw : w ≠ 0 := by omega
  have hz : z ≠ 0 := by omega
  cases idx
  · have no : cache = false := by cases cache <;> simp_all
    subst cache
    simp [load,h,hw,hz,Nat.not_lt_of_le b,Nat.not_lt_of_le e,graph]
  · simp [load,h,hw,hz,Nat.not_lt_of_le b,Nat.not_lt_of_le e,graph]
    exact fun x hx bad => False.elim (Nat.not_lt_of_le bad (room rfl x hx))

-- Changing metadata at one physical row leaves its whole suffix unchanged.
theorem suffix (ok : build hash back limit base cs = some xs) (n : Nat) (h : n ≤ cs.length) :
    build hash back limit (base+n) (cs.drop n) = some (xs.drop n) := by
  induction n generalizing cs base xs with
  | zero => simpa
  | succ n ih =>
    cases cs with
    | nil => simp at h
    | cons a tail =>
      rw [build] at ok
      obtain ⟨rest,e,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      simpa [show base+n.succ=base+1+n by omega] using ih e (by simpa using h)

theorem rejectStored (ok : build hash back limit 0 cs = some xs)
    (cell : cs[i]? = some c) (entry : xs[i]? = some x)
    (marked : raw ≠ []) (wrong : raw ≠ Special.fields x.2) :
    build hash back limit 0 (cs.set i {c with stored := raw}) = none := by
  cases e : build hash back limit 0 (cs.set i {c with stored := raw}) with
  | none => rfl
  | some table =>
    have hi := (List.getElem?_eq_some_iff.mp cell).choose
    obtain ⟨v,links,f,p,q⟩ := atRow ok cell
    have eq : v = x := Option.some.inj (f.symm.trans entry)
    subst v
    have changed : (cs.set i {c with stored := raw})[i]? = some {c with stored := raw} := by
      simp [hi]
    obtain ⟨y,other,_,a,b⟩ := atRow e changed
    have same := suffix ok (i+1) hi
    have tail := suffix e (i+1) (by rw [List.length_set]; omega)
    rw [List.drop_set_of_lt (by omega)] at tail
    rw [Option.some.inj (tail.symm.trans same)] at a
    rw [Option.some.inj (a.symm.trans p)] at b
    obtain ⟨_,_,_,k,_,_,s,_⟩ := rowInfo b
    have obs : y.2 = x.2 := k.trans (rowInfo q).2.2.2.1.symm
    exact False.elim (wrong ((s.resolve_left marked).trans (congrArg Special.fields obs)))

end Cells.Layered

#print axioms Cells.Layered.sameRow
#print axioms Cells.Layered.sameStep
#print axioms Cells.Layered.agree
#print axioms Cells.Layered.rowInfo
#print axioms Cells.Layered.linkIff
#print axioms Cells.Layered.size
#print axioms Cells.Layered.atRow
#print axioms Cells.Layered.exactSlot
#print axioms Cells.Layered.checked
#print axioms Cells.Layered.rootAgreement
#print axioms Cells.Layered.rootInfo
#print axioms Cells.Layered.record
#print axioms Cells.Layered.records
#print axioms Cells.Layered.minSize
#print axioms Cells.Layered.indexLength
#print axioms Cells.Layered.exactFrame
#print axioms Cells.Layered.readBody
#print axioms Cells.Layered.roundtrip
#print axioms Cells.Layered.fullAgreement
#print axioms Cells.Layered.readExact
#print axioms Cells.Layered.accepted
#print axioms Cells.Layered.suffix
#print axioms Cells.Layered.rejectStored


namespace Cells.Normal
open Roots (Hash)
open Cells.Union (Child)
open Layered (Item Wire project step build lookup)
open Visit (cell edges starts)
open Forest (term Good)

-- This label is used for sorting only. No length or byte restriction is
-- imposed on the synthetic key. Metadata is checked on the input path.
def key (x : Item) : Record :=
  let c := x.1
  ⟨false,c.odd,x.2.1::c.special.toNat::c.payload,c.refs⟩

def restore (k : Record) : Item :=
  let m := k.payload.headD 0
  let s := k.payload[1]?.getD 0
  (⟨s == 1,k.odd,k.payload.drop 2,k.refs⟩,m,[])

def execute (hash : Hash) (limit : Nat) (k : Record) (links : List Child) := do
  let c ← project (restore k)
  step hash false limit c links

def Evaluated (hash : Hash) (limit : Nat) (cs : List Record) (xs : List Child) :=
  xs.length = cs.length ∧ ∀ i, i < cs.length →
    execute hash limit (cell cs i) (lookup xs (edges cs i)) = xs[i]?

variable {hash : Hash} {limit i j : Nat} {cs ds : List Record} {rs ss : List Nat}
  {xs ys : List Child} {items : List Item} {ws : List Wire} {x : Item} {a b : Record}
  {row : Wire} {y : Child}

theorem restoreKey (x : Item) : restore (key x) = (x.1,x.2.1,[]) := by
  rcases x with ⟨⟨s,o,p,r⟩,m,z⟩
  cases s <;> rfl

theorem remap (x : Item) (h : project x = some row) (refs : List Nat) (bytes : List Nat) :
    project ({x.1 with refs := refs},x.2.1,bytes) = some {row with refs := refs,stored := bytes} ∧
    row.refs = x.1.refs := by
  rcases x with ⟨⟨s,o,p,r⟩,m,z⟩
  simp only [project,Graph.complete] at *
  split at h
  · contradiction
  rename_i no
  rw [ite_eq_right no]
  split at h
  · simp_all;subst row;simp
  split at h
  · contradiction
  split at h <;> simp_all <;> subst row <;> simp

theorem unmark (ok : step hash false limit row xs = some y) (refs : List Nat) :
    step hash false limit {row with refs := refs,stored := []} xs = some y := by
  rcases row with ⟨k,m,b,p,r,s⟩
  unfold step at *
  split at ok
  · rename_i h
    dsimp only at ok
    split at ok
    · rename_i checks
      cases ok
      simp only [Bool.and_eq_true] at checks
      split
      · dsimp only
        split
        · rfl
        rename_i bad
        exact False.elim (bad (by simp only [Bool.and_eq_true];exact ⟨⟨checks.1.1,rfl⟩,checks.2⟩))
      rename_i bad
      exact False.elim (bad h)
    contradiction
  contradiction

theorem rowStep (p : project x = some row) (s : step hash false limit row xs = some y) :
    execute hash limit (key x) xs = some y := by
  obtain ⟨a,_⟩ := remap x p x.1.refs []
  simp only [execute,restoreKey,a]
  exact unmark s _

theorem projectAt (p : items.mapM project = some ws) :
    ws.length = items.length ∧
    ∀ (i : Nat) x, items[i]? = some x → ∃ w, ws[i]? = some w ∧ project x = some w := by
  induction items generalizing ws with
  | nil => simp at p; simp [p]
  | cons a items ih =>
    rw [List.mapM_cons] at p
    obtain ⟨k,e,h⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨tail,q,b⟩ := Option.bind_eq_some_iff.mp h
    cases b
    obtain ⟨len,rel⟩ := ih q
    refine ⟨by simp [len],?_⟩
    intro i x hx
    cases i with
    | zero =>
      simp at hx
      subst x
      exact ⟨k,rfl,e⟩
    | succ i => exact rel i x hx

theorem keyed (p : items.mapM project = some ws) (h : build hash false limit 0 ws = some xs) :
    Depth.Valid (items.map key) ∧ Evaluated hash limit (items.map key) xs := by
  have len := (projectAt p).1
  constructor
  · rintro ⟨a,i⟩ ha j hj
    have t : (items.map key)[i]? = some a := List.mem_zipIdx_iff_getElem?.mp ha
    rw [List.getElem?_map] at t
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp t
    obtain ⟨w,hw,q⟩ := (projectAt p).2 i x hx
    have edges := (remap x q [] []).2
    have r := (Layered.exactSlot h hw).1 j (by rw [edges];exact hj)
    simpa [len] using r
  refine ⟨by simp [Layered.size h,len],?_⟩
  intro i hi
  have t := Visit.listed hi
  rw [List.getElem?_map] at t
  obtain ⟨x,hx,v⟩ := Option.map_eq_some_iff.mp t
  obtain ⟨w,hw,q⟩ := (projectAt p).2 i x hx
  have edges := (remap x q [] []).2
  have a := (Layered.exactSlot h hw).2
  rw [edges] at a
  have l : i < xs.length := by simpa [Layered.size h,len] using hi
  rw [List.getElem?_eq_getElem l] at a ⊢
  rw [Visit.edges,← v]
  exact rowStep q a

theorem sameExecution (odd : a.odd = b.odd) (label : a.payload = b.payload)
    (ok : execute hash limit a xs = some y) :
    execute hash limit b xs = some y := by
  obtain ⟨w,p,s⟩ := Option.bind_eq_some_iff.mp ok
  have change : restore b = ({(restore a).1 with refs := b.refs},(restore a).2.1,[]) := by
    simp [restore,odd,label]
  rw [execute,change,(remap _ p b.refs []).1]
  exact unmark s _

def view (xs : List Child) (i : Nat) := xs[i]?.getD (0,[])

theorem atSlot (h : Evaluated hash limit cs xs) (hi : i < cs.length) :
    execute hash limit (cell cs i) (lookup xs (edges cs i)) = some (view xs i) := by
  have t : i < xs.length := by rwa [h.1]
  simp [h.2 i hi,view,t]

theorem single {i j : Nat} (v : Depth.Valid cs) (w : Depth.Valid ds)
    (src : Evaluated hash limit cs xs) (dst : Evaluated hash limit ds ys)
    (a : i < cs.length) (b : j < ds.length) (e : term cs i = term ds j) :
    view xs i = view ys j := by
  obtain ⟨_,odd,label,t⟩ := Forest.parts v w a b e
  have same : lookup xs (edges cs i) = lookup ys (edges ds j) := by
    apply Mixed.lift t
    intro k hk l hl pair
    obtain ⟨lt,bk⟩ := Visit.forward v a hk
    exact single v w src dst bk (Visit.forward w b hl).2 pair
  have z := sameExecution odd label (atSlot src a)
  rw [same,atSlot dst b] at z
  exact (Option.some.inj z).symm
termination_by cs.length - i
decreasing_by omega

theorem transport (v : Depth.Valid cs) (w : Depth.Valid ds) (src : Evaluated hash limit cs xs)
    (h : Mixed.Covers cs ds) : ∃ ys, Evaluated hash limit ds ys := by
  classical
  let pick := fun j => if hj : j < ds.length then (h j hj).choose else 0
  have found (j : Nat) (hj : j < ds.length) :
      pick j < cs.length ∧ term cs (pick j) = term ds j := by
    simpa [pick,hj] using (h j hj).choose_spec
  let ys := (List.range ds.length).map fun j => view xs (pick j)
  have entry (j : Nat) (hj : j < ds.length) : ys[j]? = some (view xs (pick j)) := by
    simp [ys,hj]
  refine ⟨ys,by simp [ys],?_⟩
  intro j hj
  obtain ⟨hi,e⟩ := found j hj
  obtain ⟨_,odd,label,t⟩ := Forest.parts v w hi hj e
  have same : lookup xs (edges cs (pick j)) = lookup ys (edges ds j) := by
    apply Mixed.lift t
    intro a ha b hb eq
    have bound := (Visit.forward w hj hb).2
    obtain ⟨bi,matchTerm⟩ := found b bound
    have one := single v v src src (Visit.forward v hi ha).2 bi (eq.trans matchTerm.symm)
    rw [entry b bound]
    exact one
  rw [entry j hj,← same]
  exact sameExecution odd label (atSlot src hi)

theorem observations (a : Good cs rs) (b : Good ds ss)
    (src : Evaluated hash limit cs xs) (dst : Evaluated hash limit ds ys)
    (eq : Forest.roots cs rs = Forest.roots ds ss) : lookup xs rs = lookup ys ss := by
  apply Mixed.lift eq
  intro i hi j hj e
  exact single a.valid b.valid src dst (a.starts i hi) (b.starts j hj) e

theorem link (v : Depth.Valid cs) (eq : xs.length = cs.length) (hi : i < cs.length) :
    Layered.children (i+1) (xs.drop (i+1)) (edges cs i) = some (lookup xs (edges cs i)) := by
  rw [Layered.linkIff]
  constructor
  · intro j hj
    obtain ⟨lt,z⟩ := Visit.forward v hi hj
    rw [List.length_drop,eq]
    omega
  unfold lookup
  apply List.map_congr_left
  intro j hj
  have lt := (Visit.forward v hi hj).1
  rw [List.getElem?_drop,Nat.add_sub_of_le lt]


theorem recovered {i : Nat} (v : Depth.Valid cs) (q : Evaluated hash limit cs xs) :
    ∃ ws, ((cs.drop i).map restore).mapM project = some ws ∧
      build hash false limit i ws = some (xs.drop i) := by
  by_cases h : i < cs.length
  · obtain ⟨tail,p,e⟩ := recovered (i:=i+1) v q
    obtain ⟨row,pr,stepOk⟩ := Option.bind_eq_some_iff.mp (atSlot q h)
    have ref := (remap _ pr [] []).2
    have enough : i < xs.length := by rwa [q.1]
    have here : cs[i] = cell cs i := by simp [cell,h]
    refine ⟨row::tail,?_,?_⟩
    · rw [List.drop_eq_getElem_cons h,here,List.map_cons,List.mapM_cons]
      simp only [p,pr];rfl
    · rw [List.drop_eq_getElem_cons enough,build,e,ref]
      change (do let ys ← some (xs.drop (i+1))
                 let links ← Layered.children (i+1) ys (edges cs i)
                 let x ← step hash false limit row links
                 pure (x::ys)) = _
      simp [link v q.1 h,stepOk,view,enough]
  have le : xs.length ≤ i := by rw [q.1]; omega
  exact ⟨[],by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)],
    by simp [build,List.drop_eq_nil_of_le le]⟩
termination_by cs.length-i
decreasing_by omega

def read (hash : Hash) (limit : Nat) (items : List Item) (rs : List Nat) := do
  let rows ← items.mapM project
  Layered.roots hash false limit rows rs

theorem successful (ok : read hash limit items rs = some ys) :
    Good (items.map key) rs ∧ ∃ xs, Evaluated hash limit (items.map key) xs ∧
      ys = lookup xs rs ∧ (∀ y ∈ ys, y.1 = 0) := by
  obtain ⟨rows,p,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨table,b,h,bound,ne,low⟩ := Layered.rootInfo e
  obtain ⟨v,q⟩ := keyed p b
  refine ⟨⟨v,?_,?_,ne⟩,table,q,h,low⟩
  · intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    rfl
  intro i hi
  simpa [(projectAt p).1] using bound i hi

theorem target (h : Good ds ss) (q : Evaluated hash limit ds xs)
    (e : ys = lookup xs ss) (low : ∀ y ∈ ys, y.1 = 0) :
    read hash limit (ds.map restore) ss = some ys := by
  obtain ⟨rows,p,b⟩ := recovered (i:=0) h.valid q
  have links : Layered.children 0 xs ss = some ys := by
    simp [Layered.linkIff,q.1,e,lookup]
    exact h.starts
  have m : ys.all (fun x => x.1 == 0) = true :=
    List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (low x hx)
  simp only [List.drop_zero] at p b
  simp [read,p,Layered.roots,b,links,m,h.nonempty]

theorem transfer (ok : read hash limit items rs = some ys)
    (good : Good ds ss) (live : Mixed.Live ds ss)
    (eq : Forest.roots (items.map key) rs = Forest.roots ds ss) :
    read hash limit (ds.map restore) ss = some ys := by
  obtain ⟨a,xs,src,e,low⟩ := successful ok
  have cov := Mixed.coverage a.valid good.valid a.starts good.starts eq live
  obtain ⟨zs,dst⟩ := transport a.valid good.valid src cov
  exact target good dst (e.trans (observations a good src dst eq)) low

def normalize (items : List Item) (rs : List Nat) :=
  let (indices,records) := Fixed.canonical (items.map key) rs
  (indices,records.map restore)

theorem preserved (ok : read hash limit items rs = some ys) :
    read hash limit (normalize items rs).2 (normalize items rs).1 = some ys := by
  have h := (successful ok).1
  obtain ⟨a,l⟩ := Index.active h
  exact transfer ok a l (Forest.canonical h)

theorem restored (p : key x = a) (q : b.special = false) (e : a.payload = b.payload) :
    key (restore b) = b := by
  rcases x with ⟨⟨s,o,u,r⟩,m,z⟩
  subst a
  rcases b with ⟨t,l,k,d⟩
  simp only [key] at e
  simp only at q
  subst k
  subst t
  cases s <;> rfl

theorem recoverKeys (h : Good (items.map key) rs) (g : Good ds ss)
    (e : Forest.roots (items.map key) rs = Forest.roots ds ss)
    (l : Mixed.Live ds ss) : (ds.map restore).map key = ds := by
  have cv := Mixed.coverage h.valid g.valid h.starts g.starts e l
  apply List.ext_getElem
  · simp
  intro j _ hj
  obtain ⟨i,hi,t⟩ := cv j hj
  obtain ⟨_,_,p,_⟩ := Forest.parts h.valid g.valid hi hj t
  have m := Visit.listed hi
  rw [List.getElem?_map] at m
  obtain ⟨x,_,z⟩ := Option.map_eq_some_iff.mp m
  have q := g.plain _ (List.mem_of_getElem? (Visit.listed hj))
  have a := restored z q p
  simpa [cell,hj] using a

theorem canonicalKeys (h : Good (items.map key) rs) :
    (normalize items rs).2.map key = (Fixed.canonical (items.map key) rs).2 := by
  obtain ⟨a,l⟩ := Index.active h
  exact recoverKeys h a (Forest.canonical h) l

theorem trees (h : Good (items.map key) rs) :
    Forest.roots (items.map key) rs =
    Forest.roots ((normalize items rs).2.map key) (normalize items rs).1 := by
  rw [canonicalKeys h]
  exact Forest.canonical h

variable {other : List Item}

theorem same (a : Good (items.map key) rs) (b : Good (other.map key) ss) :
    Forest.roots (items.map key) rs = Forest.roots (other.map key) ss ↔
      normalize items rs = normalize other ss := by
  constructor
  · intro h
    simp only [normalize,(Forest.sameTable a b).mp h]
  intro h
  rw [trees a,trees b,h]

theorem twice (h : Good (items.map key) rs) :
    normalize (normalize items rs).2 (normalize items rs).1 = normalize items rs := by
  have again : Good ((normalize items rs).2.map key) (normalize items rs).1 := by
    rw [canonicalKeys h]
    exact (Index.active h).1
  exact (same again h).mp (trees h).symm

def width (rs : List Nat) (items : List Item) :=
  Width.digits (max items.length rs.length)

def scale (cache : Bool) (n : Nat) := if cache then 2*n else n
def lengthOf (cache : Bool) (rs : List Nat) (items : List Item) :=
  scale cache (items.flatMap (Layered.wire (width rs items))).length
def offset (cache : Bool) (rs : List Nat) (items : List Item) :=
  Width.digits (lengthOf cache rs items)

def emit (idx crc cache : Bool) (rs : List Nat) (items : List Item) :=
  Layered.frame idx crc cache (width rs items) (offset cache rs items) rs items

def encode (idx crc cache : Bool) (items : List Item) (rs : List Nat) :=
  let (starts,table) := normalize items rs
  emit idx crc cache starts table

variable {idx crc cache : Bool} {w z : Nat}

theorem capacity (cache : Bool) (w : Nat) (refs : List Nat) (pos i : Nat) (items : List Item)
    (z : Nat) (p : 0 < z)
    (h : scale cache (pos + (items.flatMap (Layered.wire w)).length) < 256^z) :
    ∀ x ∈ Layered.entries cache w refs i pos items, x < 256^z := by
  induction items generalizing pos i with
  | nil => simp [Layered.entries]
  | cons a rest ih =>
    rw [Layered.entries,List.forall_mem_cons]
    rw [List.flatMap_cons,List.length_append,← Nat.add_assoc] at h
    refine ⟨?_,ih _ _ h⟩
    cases cache with
    | false => simp only [scale,Bool.false_eq_true,ite_false] at *; omega
    | true =>
      cases z with
      | zero => omega
      | succ z =>
        simp only [scale,ite_true,Nat.pow_succ] at *
        cases decide (refs.count i > 1) <;> simp <;> omega

structure Legal (cache : Bool) (rs : List Nat) (items : List Item) : Prop where
  count : max items.length rs.length < 256^4
  area : lengthOf cache rs items < 256^8
  payload : ∀ x ∈ items, x.1.valid ∧ x.2.1 < 8 ∧ x.2.2 = []

theorem fits (a : Good (items.map key) rs) (h : Legal cache rs items) :
    Layered.fits (width rs items) (offset cache rs items) rs items := by
  have nz := List.length_pos_iff.mpr a.nonempty
  have ref := Nat.max_lt.mp (Width.fit (max items.length rs.length))
  have starts : ∀ j ∈ rs,j < items.length := by simpa [Visit.starts] using a.starts
  have nonempty : 0 < items.length := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil rs a.nonempty
    exact Nat.zero_lt_of_lt (starts j hj)
  have body := Layered.minSize (width rs items) items
  have pos : 0 < lengthOf cache rs items := by
    unfold lengthOf scale
    split <;> omega
  have area : (items.flatMap (Layered.wire (width rs items))).length <
      256^(offset cache rs items) := by
    have b := Width.fit (lengthOf cache rs items)
    unfold offset
    exact Nat.lt_of_le_of_lt (by unfold lengthOf scale; split <;> omega) b
  refine ⟨Width.positive (by omega),(Width.capacity _ _).mpr h.count,
    Width.positive pos,(Width.capacity _ _).mpr h.area,ref.1,ref.2,area,?_,?_⟩
  · intro j hj
    exact Nat.lt_trans (starts j hj) ref.1
  intro x hx
  obtain ⟨v,b,c⟩ := h.payload x hx
  refine ⟨⟨v,?_⟩,b,Or.inl c⟩
  intro j hj
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
  have listed : (items.map key)[i]? = some (key x) := by simp [hi,eq]
  have out := a.valid _ (Depth.listed listed) j hj
  simp at out
  exact Nat.lt_trans out.2 ref.1

theorem smaller (a : Good cs rs) :
    (Fixed.canonical cs rs).2.length ≤ cs.length := by
  have loaded := Import.loaded (Forest.initial a)
  obtain ⟨ne,r⟩ := Graph.rootedIff.mp (Graph.targetRoots loaded)
  have h := Visit.certificate loaded.dst loaded.dstPlain r ne
    (Weight.labels (Import.load cs rs).2)
  exact Nat.le_trans (Reindex.bounded h)
    (Nat.le_trans (Reindex.bounded loaded) (Reindex.bounded (Forest.initial a)))

def Proper (x : Item) := x.1.valid ∧ x.2.1 < 8 ∧ x.2.2 = []

theorem payload {x : Item} (h : x.1.valid) (m : x.2.1 < 8)
    (o : (key x).odd = b.odd) (p : (key x).payload = b.payload)
    (n : (key x).refs.length = b.refs.length) : Proper (restore b) := by
  have r : x.1.refs.length = b.refs.length := n
  simp only [Proper,restore,← o,← p,key,List.drop_succ_cons,List.drop_zero,List.headD_cons]
  simpa [Record.valid,r,m] using h

theorem outputRows (a : Good (items.map key) rs) (g : Good ds ss)
    (eq : Forest.roots (items.map key) rs = Forest.roots ds ss)
    (l : Mixed.Live ds ss) (fit : Layered.fits w z rs items) :
    ∀ x ∈ ds.map restore, Proper x := by
  intro y hy
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hy
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hrow
  obtain ⟨i,hi,t⟩ := Mixed.coverage a.valid g.valid a.starts g.starts eq l j hj
  obtain ⟨_,o,p,k⟩ := Forest.parts a.valid g.valid hi hj t
  have h := Visit.listed hi
  rw [List.getElem?_map] at h
  obtain ⟨x,hx,b⟩ := Option.map_eq_some_iff.mp h
  have u := fit.2.2.2.2.2.2.2.2 _ (List.mem_of_getElem? hx)
  have n := Mixed.arity k
  unfold edges at n
  rw [← b] at o p n
  simpa [cell,hj] using payload u.1.1 u.2.1 o p n

theorem total (w : Nat) (h : w ≤ 4) (q : ∀ x ∈ items, Proper x) :
    (items.flatMap (Layered.wire w)).length ≤ items.length*146 := by
  induction items with
  | nil => simp
  | cons x tail ih =>
    obtain ⟨⟨r,_,d,_⟩,_,s⟩ := q x (by simp)
    have bits : x.1.odd.toNat ≤ 1 := by cases x.1.odd <;> decide
    have refs := Nat.mul_le_mul r h
    specialize ih (fun y a => q y (by simp [a]))
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have e : (Layered.wire w x).length = x.1.payload.length + x.1.refs.length*w + 2 := by
      simp [Layered.wire,s,Frames.manyLength]
    omega

theorem outputLegal (a : Good (items.map key) rs) (fit : Layered.fits w z rs items) :
    Legal cache (normalize items rs).1 (normalize items rs).2 := by
  obtain ⟨g,l⟩ := Index.active a
  have eq := Forest.canonical a
  have proper : ∀ x ∈ (normalize items rs).2, Proper x := outputRows a g eq l fit
  have size : (normalize items rs).2.length ≤ items.length := by
    simpa [normalize] using smaller a
  have arity : rs.length = (normalize items rs).1.length := Mixed.arity eq
  have upper : max (normalize items rs).2.length (normalize items rs).1.length < 256^4 := by
    have q := Width.capacity items.length w |>.mpr fit.2.2.2.2.1
    have r := Width.capacity rs.length w |>.mpr fit.2.2.2.2.2.1
    have b := fit.2.1
    rw [Nat.max_lt]
    constructor
    · exact Nat.lt_of_le_of_lt size ((Width.capacity _ 4).mp (by omega))
    rw [← arity]
    exact (Width.capacity _ 4).mp (by omega)
  refine ⟨upper,?_,proper⟩
  have volume := total _ ((Width.capacity _ _).mpr upper) proper
  unfold lengthOf scale width
  split <;> omega

theorem available (a : Good (items.map key) rs) :
    Good ((normalize items rs).2.map key) (normalize items rs).1 := by
  rw [canonicalKeys a]
  exact (Index.active a).1

theorem encoded (src : Layered.fits w z rs items) (ok : read hash limit items rs = some ys)
    (mode : cache = true → idx = true) :
    let q := normalize items rs
    Layered.load hash true limit idx crc cache (width q.1 q.2) (offset cache q.1 q.2)
      (encode idx crc cache items rs) = some ys := by
  have g := (successful ok).1
  have f := fits (available g) (outputLegal (cache:=cache) g src)
  obtain ⟨ws,p,b⟩ := Option.bind_eq_some_iff.mp (preserved ok)
  dsimp only
  rw [← Layered.fullAgreement]
  refine (Layered.accepted (crc:=crc) f mode ?_ p).trans b
  intro _
  apply capacity _ _ _ _ _ _ _ f.2.2.1
  rw [Nat.zero_add]
  exact Width.fit _

theorem exact (src : Layered.fits w z rs items) (ok : read hash limit items rs = some ys) :
    let q := normalize items rs
    Layered.parse idx crc cache (width q.1 q.2) (offset cache q.1 q.2)
      (encode idx crc cache items rs) = some q := by
  have a := (successful ok).1
  exact Layered.roundtrip _ _ _ _ _ _ _ (fits (available a) (outputLegal a src))

theorem head (idx crc cache : Bool) (rs : List Nat) (items : List Item) :
    let raw := emit idx crc cache rs items
    (raw[4]?,raw[5]?) = (some (Frame.flag idx crc (width rs items)+cache.toNat*32),
      some (offset cache rs items)) := by
  cases idx <;> cases crc <;> cases cache <;> rfl

theorem counts (e : emit idx crc cache rs items = emit idx crc cache ss other) :
    width rs items = width ss other ∧ offset cache rs items = offset cache ss other := by
  have h := congrArg (fun raw => (raw[4]?,raw[5]?)) e
  rw [head,head] at h
  simpa [Frame.flag] using h

variable {u l : Nat} {zs : List Child}

theorem exactBytes (idx crc cache : Bool) (a : Layered.fits w z rs items)
    (b : Layered.fits u l ss other) (x : read hash limit items rs = some ys)
    (y : read hash limit other ss = some zs) :
    Forest.roots (items.map key) rs = Forest.roots (other.map key) ss ↔
      encode idx crc cache items rs = encode idx crc cache other ss := by
  rw [same (successful x).1 (successful y).1]
  constructor
  · intro e
    simp only [encode,e]
  intro e
  obtain ⟨p,q⟩ := counts (items:=(normalize items rs).2) (rs:=(normalize items rs).1)
    (other:=(normalize other ss).2) (ss:=(normalize other ss).1) e
  have h := exact (idx:=idx) (crc:=crc) (cache:=cache) a x
  dsimp only at h
  rw [e,p,q,exact b y] at h
  exact (Option.some.inj h).symm

theorem repeatBytes (idx crc cache : Bool) (ok : read hash limit items rs = some ys) :
    encode idx crc cache (normalize items rs).2 (normalize items rs).1 =
      encode idx crc cache items rs := by
  simp only [encode,twice (successful ok).1]

-- Keep the executable path on the proved materialized key and weight tables.
def fast (items : List Item) (rs : List Nat) :=
  let (roots,ordered) := Import.post (items.map key) rs
  let (t,cs) := Import.prepare ordered
  let (_,_,weights) := Weight.stages cs
  let (ss,table) := Visit.reorder cs (roots.map (Reindex.slot t)) (fun i => weights i == 0)
  (ss,table.map restore)

theorem fastEq : fast items rs = normalize items rs := by
  simp only [fast,normalize,Fixed.canonical,Import.prepareEq,Weight.stagesEq,Import.load,Import.merge]
  rfl

def fastBytes (idx crc cache : Bool) (items : List Item) (rs : List Nat) :=
  let (starts,table) := fast items rs
  emit idx crc cache starts table

theorem verified : fastBytes idx crc cache items rs = encode idx crc cache items rs := by
  simp only [fastBytes,fastEq,encode]

open Inverse (Bytes Widths dropBytes wordRead listRead)
variable {n : Nat} {bs rest : List Nat}

theorem recordRead (data : Bytes bs) (ok : Layered.read w bs = some (x,rest)) :
    Layered.valid w x ∧ bs.length = (Layered.wire w x).length + rest.length ∧ Bytes rest := by
  match bs with
  | [] | [_] => simp [Layered.read] at ok
  | a::b::tail =>
    rw [Layered.read] at ok
    dsimp only at ok
    generalize nDef : (if a%32 < 16 then 0 else Layered.width (a/32)) = n at ok
    split at ok
    · contradiction
    rename_i h
    obtain ⟨⟨c,t⟩,q,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
    have bytes : Bytes (a%16::b::tail.drop n) := by
      have y := data b (by simp)
      have suffix : Bytes tail := dropBytes data 2
      simpa [Bytes,y,show a%16 < 256 by omega] using
        (show Bytes (tail.drop n) from dropBytes suffix n)
    obtain ⟨valid,eq,bound⟩ := Inverse.recordRead bytes q
    have len := congrArg List.length eq
    simp only [List.length_cons,List.length_drop,List.length_append,Wide.wire] at len
    have ht : (tail.take n).length = n := by rw [List.length_take];omega
    refine ⟨⟨valid,by dsimp only; omega,?_⟩,?_,bound⟩
    · dsimp only
      split at nDef
      · simp [← nDef]
      exact Or.inr (ht.trans nDef.symm)
    simp only [Layered.wire,List.length_cons,List.length_append,ht]
    omega

theorem scanRead (data : Bytes bs) (ok : Layered.scan w n bs = some (items,rest)) :
    items.length = n ∧ (∀ c ∈ items, Layered.valid w c) ∧ bs.length = (items.flatMap (Layered.wire w)).length + rest.length ∧ Bytes rest := by
  induction n generalizing items bs with
  | zero =>
    simp [Layered.scan] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa using data
  | succ n ih =>
    rw [Layered.scan] at ok
    obtain ⟨⟨a,t⟩,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨as,u⟩,hu,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨bound,eq,bytes⟩ := recordRead data ha
    obtain ⟨len,all,eq',bytes'⟩ := ih bytes hu
    simp only [List.length_cons,List.flatMap_cons,List.length_append,eq,eq',len,List.forall_mem_cons,bound,bytes',Nat.add_assoc]
    simp
    exact fun a m bs h => all (a,m,bs) h

theorem candidateFit {idx : Bool} (data : Bytes bs) (widths : Widths w z)
    (ok : Layered.candidate idx w z bs = some (rs,items)) : Layered.fits w z rs items := by
  unfold Layered.candidate at ok
  obtain ⟨⟨n,b1⟩,h1,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,b2⟩,h2,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,b3⟩,h3,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨size,b4⟩,h4,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · contradiction
  obtain ⟨⟨roots,b5⟩,h5,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  generalize (if idx then n*z else 0) = skip at ok
  split at ok
  · contradiction
  obtain ⟨⟨cells,last⟩,h6,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  next length =>
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨nf,_,d1⟩ := wordRead (dropBytes data 6) h1
    obtain ⟨rf,_,d2⟩ := wordRead d1 h2
    obtain ⟨_,_,d3⟩ := wordRead d2 h3
    obtain ⟨sf,_,d4⟩ := wordRead d3 h4
    obtain ⟨rl,rv,_,d5⟩ := listRead d4 h5
    obtain ⟨nl,nv,e6,_⟩ := scanRead (dropBytes d5 _) h6
    rw [e6] at length
    obtain ⟨p,q,s,t⟩ := widths
    exact ⟨p,q,s,t,by omega,by omega,by omega,rv,nv⟩
  · contradiction

theorem source {back : Bool} (data : Bytes bs)
    (ok : Layered.load hash back limit idx crc cache w z bs = some ys) :
    ∃ rs items, Layered.parse idx crc cache w z bs = some (rs,items) ∧
      Layered.fits w z rs items ∧ read hash limit items rs = some ys := by
  have h : Layered.load hash false limit idx crc cache w z bs = some ys := by
    cases back
    · exact ok
    rw [Layered.fullAgreement]
    exact ok
  obtain ⟨⟨roots,table⟩,p,e⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at e
  split at e
  · contradiction
  rename_i guard
  have widths : Widths w z := by
    simp at guard
    unfold Widths
    omega
  refine ⟨roots,table,p,?_,e⟩
  unfold Layered.parse at p
  split at p
  · rename_i roots' items' q
    split at p
    · cases p
      exact candidateFit data widths q
    contradiction
  contradiction

theorem replay {back : Bool} {outIdx outCrc outCache : Bool} (data : Bytes bs)
    (ok : Layered.load hash back limit idx crc cache w z bs = some ys)
    (mode : outCache = true → outIdx = true) :
    ∃ rs items, Layered.parse idx crc cache w z bs = some (rs,items) ∧
      let q := normalize items rs
      Layered.load hash true limit outIdx outCrc outCache (width q.1 q.2)
        (offset outCache q.1 q.2) (fastBytes outIdx outCrc outCache items rs) = some ys ∧
      fastBytes outIdx outCrc outCache q.2 q.1 = fastBytes outIdx outCrc outCache items rs := by
  obtain ⟨starts,table,p,f,g⟩ := source data ok
  refine ⟨starts,table,p,?_⟩
  simp only [verified]
  exact ⟨encoded f g mode,repeatBytes _ _ _ g⟩

end Cells.Normal

#print axioms Cells.Normal.restoreKey
#print axioms Cells.Normal.remap
#print axioms Cells.Normal.unmark
#print axioms Cells.Normal.rowStep
#print axioms Cells.Normal.projectAt
#print axioms Cells.Normal.keyed
#print axioms Cells.Normal.sameExecution
#print axioms Cells.Normal.atSlot
#print axioms Cells.Normal.single
#print axioms Cells.Normal.transport
#print axioms Cells.Normal.observations
#print axioms Cells.Normal.link
#print axioms Cells.Normal.recovered
#print axioms Cells.Normal.successful
#print axioms Cells.Normal.target
#print axioms Cells.Normal.transfer
#print axioms Cells.Normal.preserved
#print axioms Cells.Normal.restored
#print axioms Cells.Normal.recoverKeys
#print axioms Cells.Normal.canonicalKeys
#print axioms Cells.Normal.trees
#print axioms Cells.Normal.same
#print axioms Cells.Normal.twice
#print axioms Cells.Normal.capacity
#print axioms Cells.Normal.fits
#print axioms Cells.Normal.smaller
#print axioms Cells.Normal.payload
#print axioms Cells.Normal.outputRows
#print axioms Cells.Normal.total
#print axioms Cells.Normal.outputLegal
#print axioms Cells.Normal.available
#print axioms Cells.Normal.encoded
#print axioms Cells.Normal.exact
#print axioms Cells.Normal.head
#print axioms Cells.Normal.counts
#print axioms Cells.Normal.exactBytes
#print axioms Cells.Normal.repeatBytes
#print axioms Cells.Normal.fastEq
#print axioms Cells.Normal.verified
#print axioms Cells.Normal.recordRead
#print axioms Cells.Normal.scanRead
#print axioms Cells.Normal.candidateFit
#print axioms Cells.Normal.source
#print axioms Cells.Normal.replay


namespace Cells.Boundary
open Layered (Item frame fits)
open Wide (consume word)

inductive Reader where
  | memory
  | stream
  | storage
  deriving DecidableEq

def declared (idx crc : Bool) (w z : Nat) (bs : List Nat) : Option Nat := do
  let (n,xs) ← consume w (bs.drop 6)
  let (r,ys) ← consume w xs
  let (_,zs) ← consume w ys
  let (size,_) ← consume z zs
  return 6+w+w+w+z+r*w+(if idx then n*z else 0)+size+(if crc then 4 else 0)

def enough (k : Reader) (n size : Nat) :=
  if k == .storage then n == size else decide (n ≤ size)

def crcOk (bs : List Nat) :=
  let plain := bs.take (bs.length-4)
  bs.drop (bs.length-4) == Frame.checksum plain

def repair (bs : List Nat) :=
  let plain := bs.take (bs.length-4)
  plain ++ Frame.checksum plain

def isolate (k : Reader) (idx crc : Bool) (w z : Nat) (bs : List Nat) : Option (List Nat) := do
  let n ← declared idx crc w z bs
  if !enough k n bs.length then none else
  let first := bs.take n
  if !crc then some first else
  if crcOk (if k == .memory then bs else first) then some (repair first) else none

variable {xs bs tail : List Nat} {idx crc cache : Bool} {w z : Nat}
  {rs : List Nat} {items : List Item} {k : Reader}

theorem checksum (xs : List Nat) : crcOk (xs ++ Frame.checksum xs) := by
  simp [crcOk,Frames.checksumLength]

theorem fixed (xs : List Nat) : repair (xs ++ Frame.checksum xs) = xs ++ Frame.checksum xs := by
  simp [repair,Frames.checksumLength]

theorem extent (idx crc cache : Bool) (fit : fits w z rs items) (tail : List Nat) :
    declared idx crc w z (frame idx crc cache w z rs items ++ tail) =
      some (frame idx crc cache w z rs items).length := by
  obtain ⟨_,_,_,_,n,r,size,_⟩ := fit
  have zero : 0 < 256 ^ w := Nat.pow_pos (by decide)
  cases crc <;> cases idx <;>
    simp only [declared,frame,Bool.false_eq_true,ite_true,ite_false,List.cons_append,
      List.nil_append,List.append_assoc,List.drop_succ_cons,List.drop_zero,
      word _ _ n,
      List.length_append,List.length_cons,Frames.manyLength,
      Frame.emitLength,Layered.indexLength,Frames.checksumLength] <;>
    simp [-List.length_flatMap,pure,word _ _ r,word _ _ zero,word _ _ size] <;> omega

theorem enoughIff (k : Reader) (n m : Nat) :
    enough k n m = true ↔ n ≤ m ∧ (k = .storage → n = m) := by
  cases k <;> simp [enough] <;> omega

theorem stream (fit : fits w z rs items) (tail : List Nat) :
    isolate .stream idx crc w z (frame idx crc cache w z rs items ++ tail) =
      some (frame idx crc cache w z rs items) := by
  rw [isolate,extent idx crc cache fit tail]
  cases crc
  · simp [enough]
  have h := checksum
  have a : crcOk (frame idx true cache w z rs items) := h _
  have b : repair (frame idx true cache w z rs items) = frame idx true cache w z rs items := fixed _
  simp [enough,a,b]

theorem storage (fit : fits w z rs items) (tail : List Nat) :
    isolate .storage idx crc w z (frame idx crc cache w z rs items ++ tail) =
      if tail = [] then some (frame idx crc cache w z rs items) else none := by
  rw [isolate,extent idx crc cache fit tail]
  cases crc
  · simp [enough]
  have a : crcOk (frame idx true cache w z rs items) := checksum _
  have b : repair (frame idx true cache w z rs items) = frame idx true cache w z rs items := fixed _
  simp [enough,a,b]

theorem memory (fit : fits w z rs items) (tail : List Nat) :
    let first := frame idx crc cache w z rs items
    isolate .memory idx crc w z (first ++ tail) =
      if !crc || crcOk (first ++ tail) then some first else none := by
  dsimp only
  rw [isolate,extent idx crc cache fit tail]
  cases crc
  · simp [enough]
  have b : repair (frame idx true cache w z rs items) = frame idx true cache w z rs items := fixed _
  simp [enough,b] <;> omega

def load (hash : Roots.Hash) (limit : Nat) (k : Reader) (idx crc cache : Bool) (w z : Nat)
    (bs : List Nat) :=
  (isolate k idx crc w z bs).bind (Layered.load hash false limit idx crc cache w z)

variable {hash : Roots.Hash} {limit : Nat} {ys : List Cells.Union.Child}

theorem short (decl : declared idx crc w z bs = some n) (lt : bs.length < n) :
    isolate k idx crc w z bs = none := by
  have h : enough k n bs.length = false := by
    rw [Bool.eq_false_iff]
    intro bad
    exact Nat.not_le_of_lt lt ((enoughIff _ _ _).mp bad).1
  simp [isolate,decl,h]

theorem shortHeader (h : declared idx crc w z bs = none) :
    load hash limit k idx crc cache w z bs = none := by simp [load,isolate,h]

theorem exactBuffer (fit : fits w z rs items) (k : Reader) :
    let first := frame idx crc cache w z rs items
    isolate k idx crc w z first = some first := by
  dsimp only
  cases k
  · have h := memory (idx:=idx) (crc:=crc) (cache:=cache) fit []
    cases crc
    · simpa using h
    have ok : crcOk (frame idx true cache w z rs items) := checksum _
    simpa [ok] using h
  · simpa using stream (idx:=idx) (crc:=crc) (cache:=cache) fit []
  · simpa using storage (idx:=idx) (crc:=crc) (cache:=cache) fit []

theorem reopen (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys) :
    load hash limit k idx crc cache w z bs = some ys := by
  obtain ⟨_,_,p,f,_⟩ := Normal.source data ok
  obtain rfl := Layered.exactFrame _ _ _ _ _ _ _ _ p
  rw [load,exactBuffer f k]
  exact ok

theorem sequential (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys) :
    load hash limit .stream idx crc cache w z (bs ++ tail) = some ys ∧
    declared idx crc w z (bs ++ tail) = some bs.length ∧ (bs ++ tail).drop bs.length = tail := by
  obtain ⟨_,_,p,f,_⟩ := Normal.source data ok
  obtain rfl := Layered.exactFrame _ _ _ _ _ _ _ _ p
  rw [load,stream f]
  exact ⟨ok,extent _ _ _ f tail,List.drop_left⟩

theorem strict (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys) :
    load hash limit .storage idx crc cache w z (bs ++ tail) =
      if tail = [] then some ys else none := by
  obtain ⟨_,_,p,f,_⟩ := Normal.source data ok
  obtain rfl := Layered.exactFrame _ _ _ _ _ _ _ _ p
  rw [load,storage f]
  split <;> simp [ok]

theorem whole (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys) :
    load hash limit .memory idx crc cache w z (bs ++ tail) =
      if !crc || crcOk (bs ++ tail) then some ys else none := by
  obtain ⟨_,_,p,f,_⟩ := Normal.source data ok
  obtain rfl := Layered.exactFrame _ _ _ _ _ _ _ _ p
  rw [load,memory f]
  split <;> simp [ok]

theorem unanimous (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys) :
    (∀ mode, load hash limit mode idx crc cache w z (bs ++ tail) = some ys) ↔ tail = [] := by
  constructor
  · intro all
    specialize all .storage
    rw [strict data ok] at all
    split at all
    · assumption
    contradiction
  intro e mode
  rw [e,List.append_nil]
  exact reopen data ok

theorem splitVerdict (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys) :
    load hash limit .stream idx crc cache w z (bs ++ tail) ≠
      load hash limit .memory idx crc cache w z (bs ++ tail) ↔
      crc = true ∧ crcOk (bs ++ tail) = false := by
  rw [(sequential (tail:=tail) data ok).1,whole data ok]
  cases crc <;> cases crcOk (bs ++ tail) <;> simp

theorem freshTrailer (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx true cache w z bs = some ys) :
    load hash limit .memory idx true cache w z (bs ++ (tail ++ Frame.checksum (bs ++ tail))) =
      some ys := by
  rw [whole data ok,← List.append_assoc,checksum]
  rfl

theorem nextFrame (data : Inverse.Bytes bs)
    (ok : Layered.load hash false limit idx crc cache w z bs = some ys)
    {a b c : Bool} {u v : Nat} {zs : List Cells.Union.Child}
    (bytes : Inverse.Bytes tail)
    (next : Layered.load hash false limit a b c u v tail = some zs) :
    let raw := bs ++ tail
    load hash limit .stream idx crc cache w z raw = some ys ∧
      (declared idx crc w z raw).bind (fun n =>
        load hash limit .stream a b c u v (raw.drop n)) = some zs := by
  obtain ⟨first,size,eq⟩ := sequential (tail:=tail) data ok
  dsimp only
  rw [size]
  exact ⟨first,by simp [reopen bytes next]⟩

def unchecked (idx crc cache : Bool) (w z : Nat) (rs : List Nat) (items : List Item) :=
  let body := items.flatMap (Layered.wire w)
  let index := if idx then Layered.tableBytes cache w z rs items else []
  [181,238,156,114,Frame.flag idx crc w + cache.toNat*32,z] ++ (Wide.emit w items.length ++
    (Wide.emit w rs.length ++ (Wide.emit w 0 ++ (Wide.emit z body.length ++
      (Wide.many w rs ++ (index ++ body))))))

theorem bodyLength (fit : fits w z rs items) (tail : List Nat) :
    let body := unchecked idx true cache w z rs items
    declared idx true w z (body ++ tail) = some (body.length + 4) := by
  obtain ⟨_,_,_,_,n,r,size,_⟩ := fit
  have zero : 0 < 256 ^ w := Nat.pow_pos (by decide)
  cases idx <;>
    simp [-List.length_flatMap,declared,unchecked,word _ _ n,word _ _ r,word _ _ zero,
      word _ _ size,Frames.manyLength,Frame.emitLength,Layered.indexLength] <;> omega

theorem given (a : List Nat) (h : tail.length = 4) :
    crcOk (a ++ tail) = true ↔ tail = Frame.checksum a := by
  simp [crcOk,h]

theorem corrected (a : List Nat) (h : tail.length = 4) :
    repair (a ++ tail) = a ++ Frame.checksum a := by
  simp [repair,h]

theorem damaged (fit : fits w z rs items) (h : tail.length = 4) (extra : List Nat)
    (wrong : tail ≠ Frame.checksum (unchecked idx true cache w z rs items)) :
    let raw := unchecked idx true cache w z rs items ++ tail
    isolate .stream idx true w z (raw ++ extra) = none ∧
      isolate .memory idx true w z (raw ++ extra) =
        if crcOk (raw ++ extra) then some (frame idx true cache w z rs items) else none := by
  let a := unchecked idx true cache w z rs items
  have e : declared idx true w z ((a ++ tail) ++ extra) = some (a.length+4) := by
    rw [List.append_assoc]
    exact bodyLength fit _
  have bad : crcOk (a ++ tail) = false := Bool.eq_false_iff.mpr (fun t => wrong ((given a h).mp t))
  have cut : ((a ++ tail) ++ extra).take (a.length+4) = a ++ tail := by
    simpa only [List.length_append,h] using List.take_left (l₁:=a ++ tail) (l₂:=extra)
  have le : a.length + 4 ≤ ((a ++ tail) ++ extra).length := by simp [h]
  have eq : repair (a ++ tail) = frame idx true cache w z rs items := corrected a h
  change isolate _ _ _ _ _ ((a ++ tail) ++ extra) = _ ∧
    isolate _ _ _ _ _ ((a ++ tail) ++ extra) = _
  simp only [isolate,e,bind,Option.bind,enough,beq_iff_eq,le,decide_true,ite_false,ite_true,
    Bool.not_true,cut,Bool.false_eq_true,eq]
  simp [bad]
  rfl

-- Fields projected by the reader after basic header validation.
def add (a b : Nat) : Option Nat :=
  if a+b < 2^64 then some (a+b) else none

def endAt (idx crc : Bool) (count z head body : Nat) := do
  let a ← add head (if idx then count*z else 0)
  let b ← add a body
  add b (if crc then 4 else 0)

def check (idx crc strict : Bool) (count z head body size : Nat) :=
  match endAt idx crc count z head body with
  | none => false
  | some n => enough (if strict then .storage else .memory) n size

variable {count head body size n : Nat}

theorem product (bound : count < 256^4) (off : z ≤ 8) : count*z < 2^64 := by
  have := Nat.mul_le_mul_left count off
  omega

theorem exactSum :
    endAt idx crc count z head body = some n ↔
      n = head + (if idx then count*z else 0) + body + (if crc then 4 else 0) ∧ n < 2^64 := by
  unfold endAt
  generalize (if idx then count*z else 0) = a
  generalize (if crc then 4 else 0) = b
  by_cases x : head+a < 2^64 <;> by_cases y : head+a+body < 2^64 <;>
    by_cases z : head+a+body+b < 2^64 <;> simp [add, *] <;> omega


theorem criterion {strict : Bool} :
    check idx crc strict count z head body size = true ↔
      ∃ n, n = head + (if idx then count*z else 0) + body + (if crc then 4 else 0) ∧
        n < 2^64 ∧ n ≤ size ∧ (strict = true → n = size) := by
  unfold check
  split
  · rename_i e
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨m,r,b,_⟩
    rw [exactSum.mpr ⟨r,b⟩] at e
    contradiction
  rename_i n e
  obtain ⟨r,b⟩ := exactSum.mp e
  cases strict <;> simp [enoughIff,←r,b]

theorem truncated {strict : Bool}
    (short : size < head + (if idx then count*z else 0) + body + (if crc then 4 else 0)) :
    check idx crc strict count z head body size = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨_,r,_,le,_⟩ := criterion.mp h
  omega

theorem declaredAt (fit : fits w z rs items)
    (bound : (frame idx crc cache w z rs items).length < 2^64) :
    endAt idx crc items.length z (6+w+w+w+z+rs.length*w)
      (items.flatMap (Layered.wire w)).length =
      declared idx crc w z (frame idx crc cache w z rs items ++ tail) := by
  rw [extent idx crc cache fit tail,exactSum]
  refine ⟨?_,bound⟩
  cases idx <;> cases crc <;>
    simp [-List.length_flatMap,frame,Frames.manyLength,Frame.emitLength,Layered.indexLength,
      Frames.checksumLength] <;> omega

end Cells.Boundary

#print axioms Cells.Boundary.checksum
#print axioms Cells.Boundary.fixed
#print axioms Cells.Boundary.extent
#print axioms Cells.Boundary.enoughIff
#print axioms Cells.Boundary.stream
#print axioms Cells.Boundary.storage
#print axioms Cells.Boundary.memory
#print axioms Cells.Boundary.short
#print axioms Cells.Boundary.shortHeader
#print axioms Cells.Boundary.exactBuffer
#print axioms Cells.Boundary.reopen
#print axioms Cells.Boundary.sequential
#print axioms Cells.Boundary.strict
#print axioms Cells.Boundary.whole
#print axioms Cells.Boundary.unanimous
#print axioms Cells.Boundary.splitVerdict
#print axioms Cells.Boundary.freshTrailer
#print axioms Cells.Boundary.nextFrame
#print axioms Cells.Boundary.bodyLength
#print axioms Cells.Boundary.given
#print axioms Cells.Boundary.corrected
#print axioms Cells.Boundary.damaged
#print axioms Cells.Boundary.product
#print axioms Cells.Boundary.exactSum
#print axioms Cells.Boundary.criterion
#print axioms Cells.Boundary.truncated
#print axioms Cells.Boundary.declaredAt


namespace Cells.LZ
open Envelope (accept openWith)
open Wide (word)

def more (n : Nat) : List Nat :=
  if n < 255 then [n] else 255 :: more (n-255)

def scan : List Nat → Option (Nat × List Nat)
  | [] => none
  | x::xs => if x < 255 then some (x,xs) else
      (scan xs).map (fun (n,rest) => (255+n,rest))

variable {n k d cap : Nat} {xs ys zs : List Nat}

theorem terminates (n : Nat) : scan (more n ++ xs) = some (n,xs) := by
  induction n using more.induct with
  | case1 n h => simp [more,h,scan]
  | case2 n h ih =>
    rw [more]
    simp only [h, ↓reduceIte, List.cons_append,scan]
    simp [ih,show 255+(n-255) = n by omega]

def ext (n : Nat) := if n < 15 then [] else more (n-15)
def readLen (a : Nat) (xs : List Nat) :=
  if a < 15 then some (a,xs) else
    (scan xs).map (fun (n,rest) => (15+n,rest))

theorem lengthRead (n : Nat) : readLen (min n 15) (ext n ++ xs) = some (n,xs) := by
  by_cases h : n < 15
  · simp [ext,h,readLen,Nat.min_eq_left (Nat.le_of_lt h)]
  simp [ext,h,readLen,Nat.min_eq_right (Nat.le_of_not_lt h),terminates,
    show 15+(n-15) = n by omega]

structure Link where
  raw : List Nat
  offset : Nat
  extra : Nat

def token (n k : Nat) := 16 * min n 15 + min k 15

theorem fitsToken : token n k < 256 := by unfold token; omega
theorem high : token n k / 16 = min n 15 := by unfold token; omega
theorem low : token n k % 16 = min k 15 := by unfold token; omega

def emit (x : Link) := token x.raw.length x.extra ::
  (ext x.raw.length ++ (x.raw ++ (x.offset%256 :: x.offset/256 :: ext x.extra)))

def last (lo : Nat) (xs : List Nat) := token xs.length lo :: (ext xs.length ++ xs)

def pull : List Nat → Option (List Nat × Option (Nat × Nat × List Nat))
  | [] => none
  | t::rest => do
    let (l,r) ← readLen (t/16) rest
    if l > r.length then none else
      match r.drop l with
      | [] => some (r.take l,none)
      | a::b::tail =>
        let (q,z) ← readLen (t%16) tail
        some (r.take l,some (a+256*b,q,z))
      | _ => none

theorem finish (lo : Nat) : pull (last lo xs) = some (xs,none) := by
  simp [last,pull,high,lengthRead]

theorem next (x : Link) :
    pull (emit x ++ ys) = some (x.raw,some (x.offset,x.extra,ys)) := by
  simp only [emit,List.cons_append,List.append_assoc,pull,high,lengthRead,
    low]
  simp [lengthRead,Nat.mod_add_div]

-- The byte i places after a match starts is copied from exactly d places back.
def copy (ys : List Nat) (d n : Nat) :=
  ys ++ (List.range n).map (fun i => ys[ys.length-d+i%d]!)

theorem copied : (copy ys d n).length = ys.length + n := by simp [copy]

theorem position (h : k < n) :
    (copy ys d n)[ys.length+k]? = some ys[ys.length-d+k%d]! := by
  simp [copy,h]

theorem previous (pos : 0 < d) (enough : d ≤ ys.length) (h : k < n) :
    (copy ys d n)[ys.length+k]? = (copy ys d n)[ys.length+k-d]? := by
  rw [position h]
  by_cases small : k < d
  · rw [Nat.mod_eq_of_lt small, show ys.length+k-d = ys.length-d+k by omega]
    simp only [copy,List.getElem?_append_left (show ys.length-d+k < ys.length by omega)]
    rw [List.getElem?_eq_getElem (by omega),getElem!_pos _ _ (by omega)]
  rw [show ys.length+k-d = ys.length+(k-d) by omega,position (by omega),
      ← Nat.mod_eq_sub_mod (by omega : d ≤ k)]

def link (cap : Nat) (ys : List Nat) (d k : Nat) : Option (List Nat) :=
  if 0 < d ∧ d < 65536 ∧ d ≤ ys.length ∧ ys.length + (4+k) ≤ cap then
    some (copy ys d (4+k))
  else none

def close (cap : Nat) (ys xs : List Nat) : Option (List Nat) :=
  if ys.length+xs.length ≤ cap then some (ys++xs) else none

def run (cap : Nat) : Nat → List Nat → List Nat → Option (List Nat)
  | 0,_,_ => none
  | fuel+1,ys,bs => do
    let (raw,step) ← pull bs
    match step with
    | none => close cap ys raw
    | some (d,k,rest) =>
      let out ← link cap (ys++raw) d k
      run cap fuel out rest

def write (lo : Nat) : List Link → List Nat → List Nat
  | [],tail => last lo tail
  | x::xs,tail => emit x ++ write lo xs tail

def encode := write 0

def expand (cap : Nat) : List Link → List Nat → List Nat → Option (List Nat)
  | [],ys,tail => close cap ys tail
  | x::rest,ys,tail => do
    let out ← link cap (ys++x.raw) x.offset x.extra
    expand cap rest out tail

variable {links : List Link} {fuel : Nat}

theorem enough {lo : Nat} : links.length < (write lo links xs).length := by
  induction links with
  | nil => simp [write,last]
  | cons x rest ih =>
    simp only [write,emit,List.length_cons,List.length_append]; omega

theorem agree {lo : Nat} (h : links.length < fuel) :
    run cap fuel ys (write lo links xs) = expand cap links ys xs := by
  induction links generalizing fuel ys with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n => simp [write,run,finish,expand]
  | cons x rest ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at h
      simp [write,run,next,expand,ih (fuel:=n) (by omega)]

def decode (cap : Nat) (bs : List Nat) := run cap bs.length [] bs

theorem roundTrip : decode cap (encode links xs) = expand cap links [] xs :=
  agree enough

theorem bounded (h : run cap fuel ys xs = some zs) : zs.length ≤ cap := by
  induction fuel generalizing ys xs with
  | zero => contradiction
  | succ f ih =>
    cases e : pull xs with
    | none => simp [run,e] at h
    | some p =>
      obtain ⟨raw,step⟩ := p
      cases step with
      | none =>
        simp [run,e,close] at h
        rw [← h.2,List.length_append]
        exact h.1
      | some p =>
        obtain ⟨d,k,rest⟩ := p
        cases j : link cap (ys++raw) d k with
        | none => simp [run,e,j] at h
        | some out =>
          simp [run,e,j] at h
          exact ih h

-- This specification does not inspect the cap. The size check is deferred to the end.
inductive Expansion : List Link → List Nat → List Nat → List Nat → Prop where
  | done {ys xs : List Nat} : Expansion [] ys xs (ys++xs)
  | more {x : Link} {ys xs zs : List Nat} {links : List Link} :
    0 < x.offset → x.offset < 65536 → x.offset ≤ (ys++x.raw).length →
    Expansion links (copy (ys++x.raw) x.offset (4+x.extra)) xs zs →
    Expansion (x::links) ys xs zs

theorem growth (e : Expansion links ys xs zs) : ys.length + xs.length ≤ zs.length := by
  induction e with
  | done => simp
  | more _ _ _ _ ih =>
    rw [copied,List.length_append] at ih
    omega

theorem fits (e : Expansion links ys xs zs) (h : zs.length ≤ cap) :
    expand cap links ys xs = some zs := by
  induction e with
  | done =>
    rw [List.length_append] at h
    simp [expand,close,h]
  | @more x _ _ _ _ p b q rest ih =>
    have total := growth rest
    rw [copied,List.length_append] at total
    rw [List.length_append] at q
    simp [expand,link,p,b,q,show _ + (4+x.extra) ≤ cap from Nat.le_trans
      (Nat.le_trans (Nat.le_add_right _ _) total) h, ih h]

theorem derive (h : expand cap links ys xs = some zs) : Expansion links ys xs zs := by
  induction links generalizing ys with
  | nil =>
    simp [expand,close] at h
    rw [← h.2]
    exact .done
  | cons x rest ih =>
    simp only [expand,link] at h
    split at h
    · rename_i valid
      exact .more valid.1 valid.2.1 valid.2.2.1 (ih h)
    contradiction

theorem criterion : decode cap (encode links xs) = some zs ↔
    Expansion links [] xs zs ∧ zs.length ≤ cap := by
  constructor
  · exact fun h => ⟨derive (roundTrip.symm.trans h),bounded h⟩
  · exact fun ⟨e,b⟩ => roundTrip.trans (fits e b)

theorem overflow (e : Expansion links [] xs zs) (h : cap < zs.length) :
    decode cap (encode links xs) = none := by
  cases a : decode cap (encode links xs) with
  | none => rfl
  | some result =>
    have other := (criterion.mp a).1
    have eq := (fits e (Nat.le_max_left _ result.length)).symm.trans
      (fits other (Nat.le_max_right zs.length _))
    have := bounded a
    cases eq
    omega

def packet (alg cap : Nat) (links : List Link) (tail : List Nat) :=
  alg :: (Wide.emit 4 cap ++ encode links tail)

theorem dispatch (alg : Nat) (b : cap < 256^4) (e : Expansion links [] xs zs)
    (fitsCap : zs.length ≤ cap) :
    openWith (decode cap) (packet alg cap links xs) = accept alg cap zs := by
  simp [openWith,packet,word 4 _ b,criterion.mpr ⟨e,fitsCap⟩]
  intro bad
  unfold accept
  split
  · cases alg with
    | zero => omega
    | succ k => cases k with
      | zero => omega
      | succ => rfl
  rfl

theorem tooLarge (alg : Nat) (b : cap < 256^4) (e : Expansion links [] xs zs)
    (h : cap < zs.length) :
    openWith (decode cap) (packet alg cap links xs) = none := by
  simp [openWith,packet,word 4 _ b,overflow e h]

open Inverse (Bytes)

theorem moreBytes (n : Nat) : Bytes (more n) := by
  induction n using more.induct with
  | case1 n h => simp [more,h,Bytes]; omega
  | case2 n h ih =>
    rw [more]
    simp [h,Bytes] at ih ⊢
    exact ih

theorem extBytes (n : Nat) : Bytes (ext n) := by
  unfold ext
  split
  · simp [Bytes]
  exact moreBytes _

theorem literalBytes (ok : Bytes xs) : Bytes (last 0 xs) := by
  have h := extBytes xs.length
  simp [Bytes,last, fitsToken] at h ok ⊢
  exact fun i s => s.elim (h i) (ok i)

theorem emitBytes (x : Link) (ok : Bytes x.raw) (b : x.offset < 65536) :
    Bytes (emit x) := by
  have h := extBytes x.raw.length
  have j := extBytes x.extra
  have high : x.offset / 256 < 256 := by omega
  simp [Bytes,emit,fitsToken] at ok h j ⊢
  intro a s
  rcases s with p | p | rfl | rfl | p
  · exact h _ p
  · exact ok _ p
  · omega
  · exact high
  · exact j _ p

theorem legal (ok : Bytes xs) (lits : ∀ x ∈ links, Bytes x.raw)
    (e : Expansion links ys xs zs) : Bytes (encode links xs) := by
  induction e with
  | done => exact literalBytes ok
  | @more x _ _ _ _ _ b _ _ ih =>
    have a := emitBytes x (lits _ (by simp)) b
    have z := ih ok (fun i h => lits i (by simp [h]))
    simp only [encode,write,Bytes,List.mem_append] at a z ⊢
    exact fun i h => h.elim (a i) (z i)

theorem badOffset (x : Link) (bad : x.offset = 0 ∨ 65536 ≤ x.offset ∨ x.raw.length < x.offset) :
    decode cap (encode (x::links) xs) = none := by
  rw [roundTrip,expand]
  have h : link cap ([] ++ x.raw) x.offset x.extra = none := by
    unfold link
    simp only [List.nil_append]
    split <;> first | rfl | omega
  rw [h]
  rfl

theorem unfinished : scan (List.replicate n 255) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,scan,ih]

theorem dangling (n : Nat) :
    decode cap (240::List.replicate n 255) = none := by
  simp [decode,run,pull,readLen,unfinished]


-- Select the expansion bound from the transmitted header.
def receive : List Nat → Option Envelope.Stage
  | [] => none
  | alg::rest => do
    let (limit,_) ← Wide.consume 4 rest
    openWith (decode limit) (alg::rest)

theorem chosen (alg : Nat) (b : cap < 256^4) (e : Expansion links [] xs zs)
    (fitsCap : zs.length ≤ cap) :
    receive (packet alg cap links xs) = accept alg cap zs := by
  rw [← dispatch alg b e fitsCap]
  simp [packet,receive,word 4 _ b]

theorem reject (alg : Nat) (b : cap < 256^4) (e : Expansion links [] xs zs)
    (h : cap < zs.length) :
    receive (packet alg cap links xs) = none := by
  rw [← tooLarge alg b e h]
  simp [packet,receive,word 4 _ b]

theorem baseline (b : cap ≤ 65536) (e : Expansion links [] xs zs) :
    receive (packet 0 cap links xs) = some (.baseline zs) ↔
      0 < zs.length ∧ zs.length ≤ cap := by
  by_cases h : zs.length ≤ cap
  · rw [chosen 0 (by omega) e h]
    simp [accept,b,h,List.length_pos_iff]
  simp [reject 0 (show cap < 256^4 by omega) e (by omega),h]

variable {hash : Roots.Hash} {idx crc cache back : Bool} {w z limit : Nat}

def basic (hash : Roots.Hash) (back : Bool) (limit : Nat) (idx crc cache : Bool)
    (w z : Nat) (bs : List Nat) := do
  let .baseline body ← receive bs | none
  Layered.load hash back limit idx crc cache w z body

theorem observations (b : cap ≤ 65536) (e : Expansion links [] xs zs)
    (h : 0 < zs.length ∧ zs.length ≤ cap) :
    basic hash back limit idx crc cache w z (packet 0 cap links xs) =
      Layered.load hash back limit idx crc cache w z zs := by
  simp [basic,(baseline b e).mpr h]

def improved (hash : Roots.Hash) (bs : List Nat) := do
  let .improved fields ← receive bs | none
  let x ← Direct.project fields
  Derived.admit hash [0] (Direct.graph x) 1024

theorem shape {x : Direct.Shape} (h : Direct.Valid x)
    (e : Expansion links [] xs (Direct.plain x))
    (b : (Direct.plain x).length ≤ 65536) :
    improved hash (packet 1 (Direct.plain x).length links xs) =
      Derived.admit hash [0] (Direct.graph x) 1024 := by
  have size := Direct.size h
  have pos : 0 < (Direct.plain x).length := by omega
  have dom : Envelope.Fits (Direct.plain x).length [0] (x.middle+3) := by
    simp [Envelope.Fits]
    omega
  have head := Envelope.parse dom (tail:=Direct.body x) rfl
  have ok := chosen 1 (cap:=(Direct.plain x).length) (by omega) e (by omega)
  simp [improved,ok,accept,b,pos,head,Direct.projectOk h]

theorem exactSize (e : Expansion links [] xs zs) (b : cap ≤ 65536)
    (h : zs.length ≠ cap) : receive (packet 1 cap links xs) = none := by
  by_cases small : zs.length ≤ cap
  · rw [chosen 1 (by omega) e small]
    simp [accept,h]
  exact reject _ (by omega) e (by omega)

theorem scanBack (h : Bytes xs) (a : scan xs = some (n,ys)) :
    xs = more n ++ ys := by
  induction xs generalizing n with
  | nil => contradiction
  | cons b rest ih =>
    have high := h b (by simp)
    rw [scan] at a
    split at a
    · rename_i small
      cases a
      rw [more]
      simp [small]
    rename_i big
    obtain ⟨⟨m,tail⟩,j,e⟩ := Option.map_eq_some_iff.mp a
    cases e
    have used := ih (fun i hi => h _ (by simp [hi])) j
    rw [more]
    simp only [show ¬255+m < 255 by omega,↓reduceIte,show 255+m-255=m by omega,
      List.cons_append,show b=255 by omega,used]

theorem lenBack (b : k < 16) (h : Bytes xs) (a : readLen k xs = some (n,ys)) :
    k = min n 15 ∧ xs = ext n ++ ys := by
  unfold readLen at a
  split at a
  · rename_i small
    cases a
    simp [ext,small,Nat.min_eq_left (Nat.le_of_lt small)]
  obtain ⟨⟨m,t⟩,j,e⟩ := Option.map_eq_some_iff.mp a
  cases e
  rw [ext]
  simp only [show ¬15+m < 15 by omega,↓reduceIte,show 15+m-15=m by omega,scanBack h j]
  simp; omega

theorem suffix (h : Bytes (xs++ys)) : Bytes ys :=
  fun i hi => h _ (by simp [hi])

theorem tokenBack (hi : n/16 = min k 15) (lo : n%16 = min d 15) :
    n = token k d := by unfold token; omega

theorem linkBack (h : Bytes xs) (a : pull xs = some (ys,some (d,k,zs))) :
    xs = emit ⟨ys,d,k⟩ ++ zs ∧ Bytes zs := by
  cases xs with
  | nil => contradiction
  | cons b rest =>
    obtain ⟨⟨l,r⟩,front,f⟩ := Option.bind_eq_some_iff.mp a
    have high := h b (by simp)
    obtain ⟨t,eq⟩ := lenBack (by omega : b / 16 < 16)
      (fun i hi => h i (by simp [hi])) front
    have rr : Bytes r := suffix (xs:=ext l) (by rw [← eq]; exact fun i hi => h i (by simp [hi]))
    dsimp only at f
    split at f
    · contradiction
    rename_i size
    split at f
    · cases f
    · rename_i u v rem tail
      obtain ⟨⟨q,left⟩,j,y⟩ := Option.bind_eq_some_iff.mp f
      cases y
      have good := Inverse.dropBytes rr l
      rw [tail] at good
      obtain ⟨z,e⟩ := lenBack (by omega : b % 16 < 16)
        (fun i hi => good i (by simp [hi])) j
      have small := good u (by simp)
      have app : r = r.take l ++ (u::v::(ext q++left)) := by
        rw [← e,← tail,List.take_append_drop]
      have len : (r.take l).length = l := by rw [List.length_take];omega
      have full : Bytes (ext q++left) := by
        rw [← e]
        exact fun i hi => good i (by simp [hi])
      refine ⟨?_,suffix full⟩
      simp only [emit,len,List.cons_append,List.append_assoc,tokenBack t z,
        show (u+256*v)%256 = u by omega,show (u+256*v)/256=v by omega]
      exact congrArg (List.cons _) (eq.trans (congrArg (List.append _) app))
    contradiction

theorem tailBack (h : Bytes xs) (a : pull xs = some (ys,none)) :
    ∃ lo, lo < 16 ∧ xs = write lo [] ys := by
  cases xs with
  | nil => contradiction
  | cons b rest =>
    obtain ⟨⟨l,r⟩,front,f⟩ := Option.bind_eq_some_iff.mp a
    have high := h b (by simp)
    obtain ⟨t,eq⟩ := lenBack (by omega : b / 16 < 16)
      (fun i hi => h i (by simp [hi])) front
    dsimp only at f
    split at f
    · contradiction
    rename_i size
    split at f
    · rename_i tail
      have len : r.length = l := by
        have := congrArg List.length tail
        rw [List.length_drop,List.length_nil] at this
        omega
      cases f
      refine ⟨b%16, by omega,?_⟩
      rw [write,last,← len,List.take_length,len,eq]
      exact congrArg (fun t => t :: (ext l ++ r)) (tokenBack t (by omega : b % 16 = min (b%16) 15))
    · obtain ⟨⟨q,left⟩,j,y⟩ := Option.bind_eq_some_iff.mp f
      cases y
    contradiction

theorem complete {fuel : Nat} (h : Bytes xs) (a : run cap fuel ys xs = some zs) :
    ∃ lo links tail, lo < 16 ∧ xs = write lo links tail ∧
      Expansion links ys tail zs := by
  induction fuel generalizing xs ys with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨⟨raw,step⟩,p,f⟩ := Option.bind_eq_some_iff.mp a
    cases step with
    | none =>
      obtain ⟨lo,b,e⟩ := tailBack h p
      simp [close] at f
      exact ⟨lo,[],raw,b,e,f.2 ▸ .done⟩
    | some q =>
      obtain ⟨d,k,rest⟩ := q
      obtain ⟨e,r⟩ := linkBack h p
      obtain ⟨out,j,u⟩ := Option.bind_eq_some_iff.mp f
      simp [link] at j
      obtain ⟨lo,links,tail,small,eq,exp⟩ := ih r u
      refine ⟨lo,⟨raw,d,k⟩::links,tail,small,?_,?_⟩
      · rw [write,e,eq]
      refine .more j.1.1 j.1.2.1 (by simpa using j.1.2.2.1) ?_
      rw [j.2]
      exact exp

theorem decodes (h : Bytes xs) :
    decode cap xs = some zs ↔ zs.length ≤ cap ∧
      ∃ lo links tail, lo < 16 ∧ xs = write lo links tail ∧
        Expansion links [] tail zs := by
  constructor
  · exact fun a => ⟨bounded a,complete h a⟩
  rintro ⟨size,lo,links,tail,_,rfl,e⟩
  exact (agree (lo:=lo) (xs:=tail) (links:=links) enough).trans (fits e size)

end Cells.LZ

#print axioms Cells.LZ.terminates
#print axioms Cells.LZ.lengthRead
#print axioms Cells.LZ.fitsToken
#print axioms Cells.LZ.high
#print axioms Cells.LZ.low
#print axioms Cells.LZ.finish
#print axioms Cells.LZ.next
#print axioms Cells.LZ.copied
#print axioms Cells.LZ.position
#print axioms Cells.LZ.previous
#print axioms Cells.LZ.enough
#print axioms Cells.LZ.agree
#print axioms Cells.LZ.roundTrip
#print axioms Cells.LZ.bounded
#print axioms Cells.LZ.growth
#print axioms Cells.LZ.fits
#print axioms Cells.LZ.derive
#print axioms Cells.LZ.criterion
#print axioms Cells.LZ.overflow
#print axioms Cells.LZ.dispatch
#print axioms Cells.LZ.tooLarge
#print axioms Cells.LZ.moreBytes
#print axioms Cells.LZ.extBytes
#print axioms Cells.LZ.literalBytes
#print axioms Cells.LZ.emitBytes
#print axioms Cells.LZ.legal
#print axioms Cells.LZ.badOffset
#print axioms Cells.LZ.unfinished
#print axioms Cells.LZ.dangling
#print axioms Cells.LZ.chosen
#print axioms Cells.LZ.reject
#print axioms Cells.LZ.baseline
#print axioms Cells.LZ.observations
#print axioms Cells.LZ.shape
#print axioms Cells.LZ.exactSize
#print axioms Cells.LZ.scanBack
#print axioms Cells.LZ.lenBack
#print axioms Cells.LZ.suffix
#print axioms Cells.LZ.tokenBack
#print axioms Cells.LZ.linkBack
#print axioms Cells.LZ.tailBack
#print axioms Cells.LZ.complete
#print axioms Cells.LZ.decodes


namespace Cells.Delta

abbrev Bits := List Bool

def put : Nat → Nat → Bits
  | 0,_ => []
  | w+1,x => put w (x/2) ++ [decide (x%2=1)]

def get : Nat → Bits → Option (Nat × Bits)
  | 0,bs => some (0,bs)
  | w+1,bs => do
    let (x,b::rest) ← get w bs | none
    return (2*x+b.toNat,rest)

variable {w x n i p j : Nat} {bs rest : Bits}

theorem bitLength : (put w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [put,ih]

theorem round (h : x < 2^w) : get w (put w x ++ rest) = some (x,rest) := by
  induction w generalizing x rest with
  | zero => simp at h; simp [put,get,show x = 0 by omega]
  | succ w ih =>
    rw [Nat.pow_succ] at h
    simp only [put,List.append_assoc,get,ih (show x/2 < 2^w by omega)]
    by_cases q : x%2=1 <;> simp [q] <;> omega

theorem inverse (h : get w bs = some (x,rest)) : x < 2^w ∧ bs = put w x ++ rest := by
  induction w generalizing x rest with
  | zero => simp [get] at h; simp [put,← h.1,h.2]
  | succ w ih =>
    obtain ⟨⟨z,t⟩,a,b⟩ := Option.bind_eq_some_iff.mp h
    cases t with
    | nil => contradiction
    | cons bit tail =>
      cases b
      obtain ⟨e,u⟩ := ih a
      rw [Nat.pow_succ]
      cases bit <;> simp [u,put,show (2*z+1)/2=z by omega] <;> omega

def width (n i : Nat) := (n-i-3).log2+1
def room (p : Nat) := 8-(p+1)%8

theorem cap (bound : n ≤ 1048576) : width n i ≤ 20 := by
  unfold width
  by_cases h : n-i-3 = 0
  · rw [h]; decide
  exact (Nat.log2_lt h).mpr (by omega : n-i-3 < 2^20)

theorem fits (h : j < n) : j-i-2 < 2^width n i := by
  have lim : n-i-3 < 2^width n i := Nat.lt_log2_self
  omega

def encode (n i p j : Nat) : Bits :=
  let w := width n i
  let a := room p
  let x := j-i-2
  if j=i+1 ∨ n≤i+3 then [] else
  if w < a+1 then put w x else
  if x < 2^a then true :: put a x else false :: put w x

def field (n i p : Nat) (bits : Bits) :=
  if n ≤ i+3 then some (0,bits) else
  if width n i < room p+1 then get (width n i) bits else
  match bits with
  | [] => none
  | b::tail => get (if b then room p else width n i) tail

def read (n i p : Nat) (direct : Bool) (bits : Bits) : Option (Nat × Bits) := do
  let (j,r) ← (if direct then some (i+1,bits)
    else (field n i p bits).map (fun (delta,r) => (delta+i+2,r)))
  if i < j ∧ j < n then some (j,r) else none

theorem skip (h : j < n) (k : i+1 < j) :
    field n i p (encode n i p j ++ rest) = some (j-i-2,rest) := by
  simp only [encode,field,show ¬j = i+1 by omega,false_or]
  split
  · simp [show j-i-2 = 0 by omega]
  split
  · exact round (fits h)
  by_cases b : j-i-2 < 2^room p
  · simp [b,round b]
  simp [b,round (fits (i:=i) h)]

theorem decode (h : j < n) (k : i < j) :
    read n i p (decide (j=i+1)) (encode n i p j ++ rest) = some (j,rest) := by
  by_cases direct : j=i+1
  · subst j
    simp [read,encode,h]
  simp [read,direct,skip h (show i+1 < j by omega),show j-i-2+i+2=j by omega,k,h]

variable {flag : Bool}

theorem accepted (a : read n i p flag bs = some (j,rest)) :
    i < j ∧ j < n ∧ flag = decide (j=i+1) := by
  unfold read at a
  obtain ⟨⟨v,r⟩,e,f⟩ := Option.bind_eq_some_iff.mp a
  dsimp only at f
  split at f
  · rename_i valid
    cases f
    refine ⟨valid.1,valid.2,?_⟩
    cases flag with
    | true => simp at e; simp [← e.1]
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at e
      obtain ⟨⟨delta,_⟩,_,g⟩ := Option.map_eq_some_iff.mp e
      cases g
      simp [show ¬delta+i+2=i+1 by omega]
  contradiction

theorem canonicalCost (bound : n ≤ 1048576) : (encode n i p j).length ≤ 21 := by
  have h := cap (i:=i) bound
  have g : room p ≤ 8 := Nat.sub_le _ _
  unfold encode
  dsimp only
  split
  · simp
  split
  · rw [bitLength];omega
  split <;> simp only [List.length_cons,bitLength] <;> omega

abbrev Edge := Nat × Nat
abbrev Slot := Nat × Bool

def mark (e : Edge) : Slot := (e.1,decide (e.2=e.1+1))

def emit (n : Nat) : Nat → List Edge → Bits
  | _,[] => []
  | p,(i,j)::es =>
    let bits := encode n i p j
    bits ++ emit n (p+bits.length) es

def scan (n : Nat) : Nat → List Slot → Bits → Option (List Edge × Bits)
  | _,[],xs => some ([],xs)
  | p,(i,b)::ss,xs => do
    let (j,tail) ← read n i p b xs
    let (es,r) ← scan n (p+(xs.length-tail.length)) ss tail
    return ((i,j)::es,r)

def Safe (n : Nat) (es : List Edge) := ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

variable {es : List Edge} {ss : List Slot}

theorem consumed (h : Safe n es) :
    scan n p (es.map mark) (emit n p es ++ rest) = some (es,rest) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have a := h (i,j) (by simp)
    have z : Safe n es := fun e u => h _ (by simp [u])
    simp [mark,emit,scan,decode a.2 a.1,ih z]

theorem audit (h : scan n p ss bs = some (es,rest)) :
    Safe n es ∧ ss = es.map mark := by
  induction ss generalizing p bs es with
  | nil =>
    simp [scan] at h
    simp [h.1,Safe]
  | cons s ss ih =>
    obtain ⟨i,b⟩ := s
    obtain ⟨⟨j,t⟩,a,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out,r⟩,d,u⟩ := Option.bind_eq_some_iff.mp q
    cases u
    obtain ⟨x,y,z⟩ := accepted a
    obtain ⟨g,k⟩ := ih d
    simp [Safe,x,y,z,k,mark] at g ⊢
    exact g

theorem cost (bound : n ≤ 1048576) : (emit n p es).length ≤ es.length * 21 := by
  induction es generalizing p with
  | nil => simp [emit]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have h := canonicalCost (i:=i) (p:=p) (j:=j) bound
    have g := ih (p:=(p+(encode n i p j).length))
    simp only [emit,List.length_append,List.length_cons]
    omega

theorem leastField (a : field n i p bs = some (x,rest)) :
    (encode n i p (x+i+2)).length + rest.length ≤ bs.length ∧
    ((encode n i p (x+i+2)).length + rest.length = bs.length →
      bs = encode n i p (x+i+2) ++ rest) := by
  have off : x+i+2-i-2=x := by omega
  simp only [encode,show ¬x+i+2 = i+1 by omega,false_or,off]
  unfold field at a
  split at a
  · rename_i h
    cases a
    simp [h]
  rename_i h
  simp only [h,↓reduceIte]
  split at a
  · rename_i h
    have e := (inverse a).2
    simp [h,e]
  rename_i large
  simp only [large,↓reduceIte]
  cases bs with
  | nil => contradiction
  | cons b bits =>
    cases b with
    | true =>
      have z : get (room p) bits = some (x,rest) := a
      obtain ⟨f,e⟩ := inverse z
      simp [f,e];omega
    | false =>
      have z : get (width n i) bits = some (x,rest) := a
      obtain ⟨f,e⟩ := inverse z
      by_cases q : x < 2^room p
      · simp [q,e,bitLength]
        omega
      simp [q,e];omega

theorem leastEdge (a : read n i p flag bs = some (j,rest)) :
    (encode n i p j).length + rest.length ≤ bs.length ∧
    ((encode n i p j).length + rest.length = bs.length →
      bs = encode n i p j ++ rest) := by
  unfold read at a
  obtain ⟨⟨v,r⟩,e,f⟩ := Option.bind_eq_some_iff.mp a
  dsimp only at f
  split at f
  · cases f
    cases flag with
    | true =>
      simp at e
      simp [← e.1,e.2,encode]
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at e
      obtain ⟨⟨delta,t⟩,q,g⟩ := Option.map_eq_some_iff.mp e
      cases g
      exact leastField q
  contradiction

def bitmap (es : List Edge) := es.map (fun e => (mark e).2)
def ranks (es : List Edge) := es.map Prod.fst

def slots (is : List Nat) (bits : Bits) : List Slot := is.zip bits

def block (n p : Nat) (es : List Edge) (part : Bits) :=
  bitmap es ++ part ++ emit n (p+es.length+part.length) es

def openBlock (n p : Nat) (is : List Nat) (size : Nat) (bs : Bits) := do
  if bs.length < is.length + size then none else
  let flags := bs.take is.length
  let rem := bs.drop is.length
  let (edges,tail) ← scan n (p+is.length+size) (slots is flags) (rem.drop size)
  return (edges,rem.take size,tail)

theorem marked : slots (ranks es) (bitmap es) = es.map mark := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simpa [slots,ranks,bitmap,mark] using ih

theorem reopen (h : Safe n es) :
    openBlock n p (ranks es) bs.length (block n p es bs ++ rest) = some (es,bs,rest) := by
  have width : (ranks es).length = (bitmap es).length := by simp [ranks,bitmap]
  have yes := consumed (p:=p+es.length+bs.length) (rest:=rest) h
  rw [openBlock,block]
  simp only [width,List.append_assoc,List.take_left,List.drop_left,marked]
  have sz : (bitmap es).length = es.length := by simp [bitmap]
  simp [sz,yes]

variable {is : List Nat} {part : Bits}

theorem preserved (h : (is.length = bs.length)) (e : slots is bs = es.map mark) :
    is = ranks es ∧ bs = bitmap es := by
  induction es generalizing is bs with
  | nil =>
    have l := congrArg List.length e
    simp [slots,h] at l
    simp [bitmap,ranks,l] at h ⊢
    exact h
  | cons a es ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        simp only [slots,List.zip_cons_cons,List.map_cons,List.cons.injEq] at e
        have q := ih (is:=is) (bs:=bs) (by simpa using h) e.2
        obtain ⟨u,v⟩ := Prod.mk.inj e.1
        simp [u,v,q.1,q.2,ranks,bitmap,mark]

theorem opened (h : openBlock n p is x bs = some (es,part,rest)) :
    Safe n es ∧ is = ranks es ∧ bs.take is.length = bitmap es ∧
      part = (bs.drop is.length).take x ∧ part.length=x := by
  unfold openBlock at h
  split at h
  · contradiction
  rename_i len
  obtain ⟨⟨a,v⟩,q,g⟩ := Option.bind_eq_some_iff.mp h
  cases g
  obtain ⟨s,t⟩ := audit q
  have big : is.length = (bs.take is.length).length := by rw [List.length_take];omega
  have e := preserved big t
  refine ⟨s,e.1,e.2,rfl,?_⟩
  rw [List.length_take,List.length_drop]
  omega

def pad (p : Nat) := List.replicate ((8-p%8)%8) false
def aligned (n p : Nat) (es : List Edge) (part : Bits) :=
  let body := block n p es part
  body ++ pad (p+body.length)

def unpack (n p : Nat) (is : List Nat) (size : Nat) (bs : Bits) := do
  let (edges,chunk,tail) ← openBlock n p is size bs
  let expected := pad (p+(bs.length-tail.length))
  if tail.take expected.length = expected then some (edges,chunk,tail.drop expected.length)
  else none

theorem boundary : (p+(aligned n p es bs).length)%8 = 0 := by
  simp [aligned,pad]
  omega

theorem roundTrip :
    Safe n es →
    unpack n p (ranks es) part.length (aligned n p es part ++ rest) =
      some (es,part,rest) := by
  intro ok
  simp only [unpack,aligned,List.append_assoc,reopen ok]
  simp

theorem sound (h : unpack n p is x bs = some (es,part,rest)) :
    Safe n es ∧ is = ranks es ∧ bs.take is.length = bitmap es ∧ part.length = x := by
  obtain ⟨⟨a,v,z⟩,q,g⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at g
  split at g
  · cases g
    obtain ⟨s,t,u,_,w⟩ := opened q
    exact ⟨s,t,u,w⟩
  contradiction

theorem truncated (h : bs.length < is.length+x) :
    unpack n p is x bs = none := by simp [unpack,openBlock,h]

theorem invalid (bad : ¬ Safe n es) :
    unpack n p is x bs ≠ some (es,part,rest) := fun ok => bad (sound ok).1

theorem missingBit (h : bs.length < w) : get w bs = none := by
  cases a : get w bs with
  | none => rfl
  | some z =>
    obtain ⟨n,t⟩ := z
    have e := congrArg List.length (inverse a).2
    rw [List.length_append,bitLength] at e
    omega

theorem unflagged (h : i+3 < n) (g : width n i < room p+1)
    (s : bs.length < width n i) : read n i p false bs = none := by
  simp [read,field,show ¬ n≤i+3 by omega,g,missingBit s]

theorem noFlag (h : i+3 < n) (g : room p < width n i) :
    read n i p false [] = none := by
  simp [read,field,show ¬ n≤i+3 by omega,show ¬width n i < room p+1 by omega]

theorem flagged (h : i+3 < n) (g : room p < width n i)
    (s : bs.length < if flag then room p else width n i) :
    read n i p false (flag::bs) = none := by
  simp [read,field,show ¬ n≤i+3 by omega,show ¬width n i < room p+1 by omega,missingBit s]

theorem lastDefault (h : n ≤ i+2) : read n i p false bs = none := by
  simp [read,field,show n≤i+3 by omega,h]

theorem lastDirect (h : n ≤ i+1) : read n i p true bs = none := by
  simp [read,show ¬i+1<n by omega]


def octets (bytes : List Nat) := bytes.flatMap (put 8)

def collect : Nat → Bits → Option (List Nat)
  | 0,xs => if xs.isEmpty then some [] else none
  | k+1,xs => do
    let (x,r) ← get 8 xs
    let ys ← collect k r
    return x::ys

theorem bytesLength (data : List Nat) : (octets data).length = data.length * 8 := by
  induction data with
  | nil => rfl
  | cons a data ih =>
    simp only [octets,List.flatMap_cons,List.length_append,bitLength,List.length_cons] at *
    omega

theorem toBytes {k : Nat} {data : List Nat} (h : collect k bs = some data) :
    octets data = bs ∧ Inverse.Bytes data ∧ data.length = k := by
  induction k generalizing data bs with
  | zero =>
    simp [collect] at h
    simp [h.1,h.2,octets,Inverse.Bytes]
  | succ k ih =>
    obtain ⟨⟨x,r⟩,a,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,b,e⟩ := Option.bind_eq_some_iff.mp q
    cases e
    obtain ⟨small,u⟩ := inverse a
    obtain ⟨f,g,l⟩ := ih b
    simp [octets,Inverse.Bytes,small,l,u] at f g ⊢
    exact ⟨f,g⟩

theorem collectAll (h : bs.length = x*8) : ∃ data, collect x bs = some data := by
  have take : ∀ w : Nat, ∀ b : Bits, w ≤ b.length → ∃ y t, get w b = some (y,t) := by
    intro w
    induction w with
    | zero => exact fun b _ => ⟨0,b,rfl⟩
    | succ w ih =>
      intro b len
      obtain ⟨y,t,e⟩ := ih b (by omega)
      have sz := congrArg List.length (inverse e).2
      rw [List.length_append,bitLength] at sz
      cases t with
      | nil => simp at sz;omega
      | cons a t => simp [get,e]
  induction x generalizing bs with
  | zero => simp at h; simp [collect,h]
  | succ x ih =>
    obtain ⟨y,t,e⟩ := take 8 bs (by omega)
    have sz := congrArg List.length (inverse e).2
    rw [List.length_append,bitLength] at sz
    obtain ⟨data,z⟩ := ih (bs:=t) (by omega)
    simp [collect,e,z]

theorem alignedBytes :
    ∃ data, octets data = aligned n 0 es part ∧ Inverse.Bytes data := by
  have b := boundary (n:=n) (p:=0) (es:=es) (bs:=part)
  obtain ⟨data,z⟩ := collectAll (bs:=aligned n 0 es part)
    (x:=(aligned n 0 es part).length/8) (by omega)
  exact ⟨data,(toBytes z).1,(toBytes z).2.1⟩

def metadata (degrees : List Nat) := degrees.flatMap fun d => [d,128]
def sources (degrees : List Nat) :=
  degrees.zipIdx.flatMap fun (d,i) => List.replicate d i

def descriptors : Nat → List Nat → Option (List Nat × List Nat)
  | 0,raw => some ([],raw)
  | n+1,d::128::raw => do
    if d>4 then none else
    let (ds,z) ← descriptors n raw
    return (d::ds,z)
  | _,_ => none

theorem parsed {ds data : List Nat} (ok : ∀ d ∈ ds, d ≤ 4) :
    descriptors ds.length (metadata ds ++ data) = some (ds,data) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have size := ok d (by simp)
    have t := ih (fun k h => ok k (by simp [h]))
    simp [descriptors,metadata,Nat.not_lt.mpr size] at t ⊢
    simp [t]

def parse : Envelope.Header → Option (List Edge)
  | ([0],n,rest) => do
    let (ds,wire) ← descriptors n rest
    let (edges,_,tail) ← unpack n 0 (sources ds) 0 (octets wire)
    if tail.isEmpty then some edges else none
  | _ => none

def packet (raw : List Nat) := do
  let .improved fields ← LZ.receive raw | none
  parse fields

variable {ds data : List Nat}

theorem sectionRead (ok : ∀ d ∈ ds, d ≤ 4) (same : sources ds = ranks es)
    (good : Safe ds.length es) (bits : octets data = aligned ds.length 0 es []) :
    parse ([0],ds.length,metadata ds ++ data) = some es := by
  have k := roundTrip (p:=0) (part:=[]) (rest:=[]) good
  simp only [List.append_nil,List.length_nil] at k
  simp [parse,parsed ok,same,bits,k]

theorem packetRead {links : List LZ.Link} {tail body : List Nat}
    (ok : ∀ d ∈ ds, d ≤ 4) (same : sources ds = ranks es)
    (good : Safe ds.length es) (bits : octets data = aligned ds.length 0 es [])
    (size : 0 < ds.length ∧ ds.length ≤ 1048576)
    (shape : body = Envelope.headBytes [0] ds.length (metadata ds ++ data))
    (limit : body.length ≤ 65536)
    (ex : LZ.Expansion links [] tail body) :
    packet (LZ.packet 1 body.length links tail) = some es := by
  have le : ds.length ≤ body.length := by
    have h : ∀ a : List Nat, (metadata a).length = 2*a.length := by
      intro a
      induction a with
      | nil => rfl
      | cons d a ih =>
        simp [metadata] at ih ⊢
        omega
    rw [shape]
    simp only [Envelope.headBytes,List.length_append,h]
    omega
  have valid : Envelope.Fits body.length [0] ds.length := by simp [Envelope.Fits];omega
  have head := Envelope.parse valid shape
  have chosen := LZ.chosen 1 (cap:=body.length) (by omega) ex (by omega)
  simp [packet,chosen,Envelope.accept,limit,show 0<body.length by omega,head,
    sectionRead ok same good bits]


theorem compactAligned : 1 ≤ room p ∧ room p ≤ 8 ∧ (p+1+room p)%8 = 0 := by
  unfold room
  omega

end Cells.Delta

#print axioms Cells.Delta.bitLength
#print axioms Cells.Delta.round
#print axioms Cells.Delta.inverse
#print axioms Cells.Delta.cap
#print axioms Cells.Delta.fits
#print axioms Cells.Delta.skip
#print axioms Cells.Delta.decode
#print axioms Cells.Delta.accepted
#print axioms Cells.Delta.canonicalCost
#print axioms Cells.Delta.consumed
#print axioms Cells.Delta.audit
#print axioms Cells.Delta.cost
#print axioms Cells.Delta.leastField
#print axioms Cells.Delta.leastEdge
#print axioms Cells.Delta.marked
#print axioms Cells.Delta.reopen
#print axioms Cells.Delta.preserved
#print axioms Cells.Delta.opened
#print axioms Cells.Delta.boundary
#print axioms Cells.Delta.roundTrip
#print axioms Cells.Delta.sound
#print axioms Cells.Delta.truncated
#print axioms Cells.Delta.invalid
#print axioms Cells.Delta.missingBit
#print axioms Cells.Delta.unflagged
#print axioms Cells.Delta.noFlag
#print axioms Cells.Delta.flagged
#print axioms Cells.Delta.lastDefault
#print axioms Cells.Delta.lastDirect
#print axioms Cells.Delta.bytesLength
#print axioms Cells.Delta.toBytes
#print axioms Cells.Delta.collectAll
#print axioms Cells.Delta.alignedBytes
#print axioms Cells.Delta.parsed
#print axioms Cells.Delta.sectionRead
#print axioms Cells.Delta.packetRead
#print axioms Cells.Delta.compactAligned


namespace Cells.Segment
open Delta (Bits)

abbrev Row := Nat × Bits
def width (n : Nat) := if n < 128 then 128+n else (n/8+1)%128
def lead (w : Nat) := if w ≥ 128 then w%8 else 0
def count (w : Nat) := if 128 ≤ w then w-128-w%8 else if w=0 then 1024 else 8*w

def front (xs : Bits) := xs.take (lead (width xs.length))
def mainBits (xs : Bits) :=
  if xs.length < 128 then xs.drop (xs.length%8)
  else List.replicate (7-xs.length%8) false ++ true :: xs

def strip : Bits → Option Bits
  | [] => none
  | true::xs => some xs
  | false::xs => strip xs

def decode (w : Nat) (xs ys : Bits) : Option Bits :=
  if w ≥ 128 then some (xs++ys) else strip ys

variable {n w d : Nat} {xs ys zs : Bits}

theorem range (h : n < 1024) : width n < 256 := by unfold width;split <;> omega
theorem short : 128 ≤ width n ↔ n < 128 := by unfold width;split <;> omega
theorem leading : lead (width n) = if n < 128 then n%8 else 0 := by
  simp only [lead,short]
  unfold width
  split <;> omega

theorem size (h : n < 1024) :
    count (width n) = if n < 128 then n-n%8 else n-n%8+8 := by
  unfold count width
  split <;> split <;> first | omega | split <;> omega

theorem splitLength : (front xs).length = lead (width xs.length) := by
  rw [front,List.length_take,leading]
  split <;> omega

theorem payloadLength (h : xs.length < 1024) :
    (mainBits xs).length = count (width xs.length) := by
  rw [size h,mainBits]
  split <;> simp <;> omega

theorem unmark (n : Nat) : strip (List.replicate n false ++ true::xs) = some xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,strip,ih]

theorem noMarker (n : Nat) : strip (List.replicate n false) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,strip,ih]

theorem recover : decode (width xs.length) (front xs) (mainBits xs) = some xs := by
  simp only [decode,short,front,leading,mainBits]
  split
  · simp
  exact unmark _

abbrev Field := Nat × Nat
def valid (d : Nat) := d/16 ≤ 1 ∧ d%16 ≤ 4
def Legal (rs : List Row) := ∀ r ∈ rs, valid r.1 ∧ r.2.length < 1024
def field (r : Row) : Field := (r.1,width r.2.length)
def prefixes (rs : List Row) := rs.flatMap fun r => front r.2
def bodies (rs : List Row) := rs.flatMap fun r => mainBits r.2
def prefixSize (fs : List Field) := (fs.map (fun f => lead f.2)).sum
def bodySize (fs : List Field) := (fs.map (fun f => count f.2)).sum
def descriptors (rs : List Row) := rs.flatMap fun r => [r.1,width r.2.length]
def ranks (fs : List Field) := Delta.sources (fs.map (fun f => f.1%16))

def read : Nat → List Nat → Option (List Field × List Nat)
  | 0,raw => some ([],raw)
  | n+1,d::w::raw => do
    if d/16 > 1 ∨ d%16 > 4 ∨ w ≥ 256 then none else
    let (rest,bs) ← read n raw
    return ((d,w)::rest,bs)
  | _,_ => none

def join : List Field → Bits → Bits → Option (List Row)
  | [],as,bs => if as.isEmpty && bs.isEmpty then some [] else none
  | (d,w)::fs,as,bs => do
    if as.length < lead w ∨ bs.length < count w then none else
    let x ← decode w (as.take (lead w)) (bs.take (count w))
    let rs ← join fs (as.drop (lead w)) (bs.drop (count w))
    return (d,x)::rs

variable {rs : List Row} {fs : List Field} {raw : List Nat}
theorem parsed (h : Legal rs) :
    read rs.length (descriptors rs ++ raw) = some (rs.map field,raw) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have b := h r (by simp)
    have k := ih (fun i hi => h i (by simp [hi]))
    have g := range b.2
    unfold valid at *
    simp [read,descriptors,b.1.1,b.1.2,g,field] at k ⊢
    simp [k]

theorem lengths (h : Legal rs) :
    (prefixes rs).length = prefixSize (rs.map field) ∧
    (bodies rs).length = bodySize (rs.map field) := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have b := h r (by simp)
    obtain ⟨k,l⟩ := ih (fun i hi => h i (by simp [hi]))
    simp [prefixes,bodies,field,splitLength,payloadLength b.2,prefixSize,bodySize] at k l ⊢
    exact ⟨k,l⟩

theorem combined (h : Legal rs) :
    join (rs.map field) (prefixes rs) (bodies rs) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have b := h r (by simp)
    have k := ih (fun i hi => h i (by simp [hi]))
    simp only [prefixes,bodies,field,List.map_cons,List.flatMap_cons,join] at k ⊢
    rw [← splitLength,← payloadLength b.2]
    simp [recover,k]

theorem exact (h : join fs xs ys = some rs) :
    xs.length = prefixSize fs ∧ ys.length = bodySize fs ∧ rs.length = fs.length := by
  induction fs generalizing xs ys rs with
  | nil =>
    simp [join] at h
    simp [prefixSize,bodySize,h]
  | cons f fs ih =>
    obtain ⟨d,w⟩ := f
    rw [join] at h
    split at h
    · contradiction
    obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,z,e⟩ := Option.bind_eq_some_iff.mp q
    cases e
    have g := ih z
    simp only [List.length_drop] at g
    simp [prefixSize,bodySize] at g ⊢
    omega

def parse (n : Nat) (bs : List Nat) := do
  let (fields,bytes) ← read n bs
  let (edges,part,tail) ← Delta.unpack n 0 (ranks fields) (prefixSize fields) (Delta.octets bytes)
  let rows ← join fields part tail
  return (rows,edges)

variable {es : List Delta.Edge}
def wire (rs : List Row) (es : List Delta.Edge) :=
  Delta.aligned rs.length 0 es (prefixes rs) ++ bodies rs

theorem roundTrip (h : Legal rs) (same : ranks (rs.map field) = Delta.ranks es)
    (safe : Delta.Safe rs.length es) (bits : Delta.octets raw = wire rs es) :
    parse rs.length (descriptors rs ++ raw) = some (rs,es) := by
  simp [parse,parsed h,bits,wire,same,← (lengths h).1,Delta.roundTrip safe,combined h]

theorem aligned (h : Legal rs) : (bodies rs).length % 8 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have b := h r (by simp)
    have k := ih (fun i hi => h i (by simp [hi]))
    simp only [bodies,List.flatMap_cons,List.length_append,payloadLength b.2,size b.2] at k ⊢
    split <;> omega

theorem existsWire (h : Legal rs) : ∃ data, Delta.octets data = wire rs es ∧ Inverse.Bytes data := by
  have b := Delta.boundary (n:=rs.length) (p:=0) (es:=es) (bs:=prefixes rs)
  have c := aligned h
  have d : (wire rs es).length % 8 = 0 := by rw [wire,List.length_append]; omega
  obtain ⟨data,z⟩ := Delta.collectAll (bs:=wire rs es) (x:=(wire rs es).length/8) (by omega)
  exact ⟨data,(Delta.toBytes z).1,(Delta.toBytes z).2.1⟩

def packet (data : List Nat) := do
  let .improved (roots,n,bytes) ← LZ.receive data | none
  let (rows,edges) ← parse n bytes
  return (roots,rows,edges)

theorem descriptorSize : (descriptors rs).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [descriptors] at ih ⊢
    omega

theorem packetRead {links : List LZ.Link} {tail body roots : List Nat}
    (h : Legal rs) (same : ranks (rs.map field) = Delta.ranks es)
    (safe : Delta.Safe rs.length es) (bits : Delta.octets raw = wire rs es)
    (shape : body = Envelope.headBytes roots rs.length (descriptors rs ++ raw))
    (validRoots : Envelope.Fits body.length roots rs.length)
    (limit : body.length ≤ 65536)
    (ex : LZ.Expansion links [] tail body) :
    packet (LZ.packet 1 body.length links tail) = some (roots,rs,es) := by
  have pos : 0 < body.length := by unfold Envelope.Fits at validRoots;omega
  have head := Envelope.parse validRoots shape
  have chosen := LZ.chosen 1 (cap:=body.length) (by omega) ex (by omega)
  simp [packet,chosen,Envelope.accept,limit,pos,head,roundTrip h same safe bits]

theorem outputBound (h : Legal rs) :
    (prefixes rs).length ≤ 7*rs.length ∧ (bodies rs).length ≤ 1024*rs.length := by
  induction rs with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons r rs ih =>
    have b := (h r (by simp)).2
    have k := ih (fun i hi => h i (by simp [hi]))
    simp only [bodies,prefixes,List.flatMap_cons,List.length_append,List.length_cons,
      splitLength,leading,payloadLength b,size b] at k ⊢
    split <;> omega

theorem failed (h : xs.length ≠ prefixSize fs ∨ ys.length ≠ bodySize fs) :
    join fs xs ys = none := by
  cases e : join fs xs ys with
  | none => rfl
  | some rows => have g := exact e; omega

theorem missing (h : w < 128) :
    join ((d,w)::fs) xs (List.replicate (count w) false ++ ys) = none := by
  rw [join]
  split
  · rfl
  simp [decode,Nat.not_le.mpr h,noMarker]

theorem padUnique (k : Nat) (h : strip xs = some ys)
    (n : xs.length = ys.length + k + 1) :
    xs = List.replicate k false ++ true::ys := by
  induction xs generalizing k with
  | nil => contradiction
  | cons b xs ih =>
    cases b with
    | true =>
      cases h
      simp at n
      rw [show k=0 by omega]
      rfl
    | false =>
      have smaller : ys.length < xs.length := by
        clear ih n
        induction xs with
        | nil => contradiction
        | cons c tail it =>
          cases c
          · have := it h; simp;omega
          cases h
          simp
      rw [List.length_cons] at n
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ,List.cons_append,ih k h (by omega)]

theorem markerShorter (ok : strip xs = some ys) : ys.length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    cases b
    · have := ih ok; simp;omega
    cases ok
    simp

theorem acceptedLength (bound : w < 256) (a : xs.length = lead w)
    (b : ys.length = count w) (ok : decode w xs ys = some zs) :
    zs.length < 1024 := by
  unfold decode at ok
  split at ok
  · cases ok
    unfold lead at a
    unfold count at b
    rw [List.length_append]
    split at a <;> split at b <;> omega
  have := markerShorter ok
  unfold count at b
  split at b
  · omega
  split at b <;> omega

theorem regular (h : join fs xs ys = some rs)
    (fields : ∀ f ∈ fs, valid f.1 ∧ f.2 < 256) : Legal rs := by
  induction fs generalizing xs ys rs with
  | nil =>
    simp [join] at h
    simp [Legal,h.2]
  | cons f fs ih =>
    obtain ⟨d,w⟩ := f
    have bound := fields (d,w) (by simp)
    rw [join] at h
    split at h
    · contradiction
    obtain ⟨x,a,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rows,z,e⟩ := Option.bind_eq_some_iff.mp q
    cases e
    have g := ih z (fun i hi => fields _ (by simp [hi]))
    have size := acceptedLength (w:=w) bound.2 (xs:=xs.take (lead w)) (ys:=ys.take (count w))
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) a
    intro r mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst r
      exact ⟨bound.1,size⟩
    exact g _ tail

theorem readValid {tail : List Nat} (h : read n raw = some (fs,tail)) :
    ∀ f ∈ fs, valid f.1 ∧ f.2 < 256 := by
  induction n generalizing raw fs with
  | zero => simp [read] at h; simp [h.1]
  | succ n ih =>
    match raw with
    | [] | [_] => contradiction
    | d::w::rest =>
      rw [read] at h
      split at h
      · contradiction
      obtain ⟨⟨ls,bs⟩,q,g⟩ := Option.bind_eq_some_iff.mp h
      cases g
      intro r mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst r
        simp [valid]
        omega
      exact ih q _ tail

theorem sound (h : parse n raw = some (rs,es)) : Legal rs ∧ Delta.Safe n es := by
  unfold parse at h
  obtain ⟨⟨ls,bs⟩,q,g⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨edges,part,tail⟩,u,v⟩ := Option.bind_eq_some_iff.mp g
  obtain ⟨rows,j,e⟩ := Option.bind_eq_some_iff.mp v
  cases e
  exact ⟨regular j (readValid q),(Delta.sound u).1⟩

end Cells.Segment

#print axioms Cells.Segment.range
#print axioms Cells.Segment.short
#print axioms Cells.Segment.leading
#print axioms Cells.Segment.size
#print axioms Cells.Segment.splitLength
#print axioms Cells.Segment.payloadLength
#print axioms Cells.Segment.unmark
#print axioms Cells.Segment.noMarker
#print axioms Cells.Segment.recover
#print axioms Cells.Segment.parsed
#print axioms Cells.Segment.lengths
#print axioms Cells.Segment.combined
#print axioms Cells.Segment.exact
#print axioms Cells.Segment.roundTrip
#print axioms Cells.Segment.aligned
#print axioms Cells.Segment.existsWire
#print axioms Cells.Segment.descriptorSize
#print axioms Cells.Segment.packetRead
#print axioms Cells.Segment.outputBound
#print axioms Cells.Segment.failed
#print axioms Cells.Segment.missing
#print axioms Cells.Segment.padUnique
#print axioms Cells.Segment.markerShorter
#print axioms Cells.Segment.acceptedLength
#print axioms Cells.Segment.regular
#print axioms Cells.Segment.readValid
#print axioms Cells.Segment.sound

namespace Cells.Minimum
open Wide

-- A complete BOC discounts one reference, regardless of the root count.
-- The standalone record parsers intentionally have a wider domain.
def required (n w : Nat) := 2*n + (n-1)*w

def fields (w z : Nat) (bs : List Nat) : Option Bool := do
  let (n,bs) ← consume w bs
  let (_,bs) ← consume w bs
  let (_,bs) ← consume w bs
  let (size,_) ← consume z bs
  return decide (0 < n ∧ required n w ≤ size)

def header : List Nat → Bool
  | _::_::_::_::flags::z::bs =>
    let w := flags%8
    if 0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 then (fields w z bs).getD false else false
  | _ => false

theorem native (n w : Nat) (pos : 0 < n) :
    required n w = n*(2+w)-w := by
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [required,Nat.succ_sub_one,Nat.mul_add,Nat.succ_mul]
    omega

theorem checked (n w : Nat) (pos : 0 < n) (bound : n < 2^32) (width : w ≤ 4) :
    w ≤ n*(2+w) ∧ n*(2+w) < 2^64 := by
  have lower := Nat.mul_le_mul_right (2+w) pos
  have upper := Nat.mul_le_mul (Nat.le_of_lt bound) (show 2+w ≤ 6 by omega)
  omega

theorem descriptors (n w size : Nat) (ok : required n w ≤ size) :
    n ≤ size/2 := by unfold required at ok; omega

theorem encoded (a b c d flags z n r absent size : Nat) (tail : List Nat)
    (hw : 0 < flags%8 ∧ flags%8 ≤ 4) (hz : 0 < z ∧ z ≤ 8)
    (hn : n < 256^(flags%8)) (hr : r < 256^(flags%8))
    (ha : absent < 256^(flags%8)) (hs : size < 256^z) :
    header (a::b::c::d::flags::z::(emit (flags%8) n ++ (emit (flags%8) r ++
      (emit (flags%8) absent ++ (emit z size ++ tail))))) =
      decide (0 < n ∧ required n (flags%8) ≤ size) := by
  simp [header,fields,hw.1,hw.2,hz.1,hz.2,word _ _ hn,word _ _ hr,word _ _ ha,word _ _ hs]

theorem split (n w size : Nat) (pos : 0 < n) :
    required n w ≤ size ↔ ¬ size < n*(2+w)-w := by
  rw [native n w pos,Nat.not_lt]

theorem twoRoots :
    !header [181,238,156,114,1,1,2,2,0,4,0,1,0,0,0,0] &&
    header [181,238,156,114,1,1,2,2,0,5,0,1,0,0,0,2,0] := by decide

end Cells.Minimum

#print axioms Cells.Minimum.native
#print axioms Cells.Minimum.checked
#print axioms Cells.Minimum.descriptors
#print axioms Cells.Minimum.encoded
#print axioms Cells.Minimum.split
#print axioms Cells.Minimum.twoRoots

namespace Cells.Admission
open Frames
variable {cs : List Record} {rs : List Nat} {w z : Nat} {k : Kind}

theorem linkBytes (ds : List Record) (w : Nat) :
    (ds.map (extra w)).sum =
      (ds.map (fun c => c.payload.length)).sum + (ds.flatMap Record.refs).length*w := by
  induction ds with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.add_mul,ih]
    unfold extra
    omega

theorem header (fit : fits k w z rs cs) (crc : Bool) :
    Minimum.header (write k crc w z rs cs) =
      decide (0 < cs.length ∧ Minimum.required cs.length w ≤ body w cs) := by
  obtain ⟨pw,bw,pz,bz,n,r,size,_⟩ := fit.1
  have generic (flags : Nat) (low : flags%8 = w) (tail : List Nat) :=
    Minimum.encoded 181 238 156 114 flags z cs.length rs.length 0
      (body w cs) tail (by omega) ⟨pz,bz⟩ (by rwa [low]) (by rwa [low])
      (Nat.pow_pos (by decide)) size
  have applyHeader (flags : Nat) (low : flags%8 = w) (tail : List Nat) :=
    show Minimum.header (181::238::156::114::flags::z::(Wide.emit w cs.length ++
      (Wide.emit w rs.length ++ (Wide.emit w 0 ++ (Wide.emit z (body w cs) ++ tail))))) =
      decide (0 < cs.length ∧ Minimum.required cs.length w ≤ body w cs) from by
      simpa only [low] using generic flags low tail
  cases k with
  | basic idx =>
    cases crc <;>
      simp only [write,Frame.frame,Bool.false_eq_true,ite_false,ite_true,List.cons_append,
        List.nil_append,List.append_assoc] <;>
      apply applyHeader <;> cases idx <;> simp [Frame.flag] <;> omega
  | cache =>
    cases crc <;>
      simp only [write,Cache.frame,Bool.false_eq_true,ite_false,ite_true,List.cons_append,
        List.nil_append,List.append_assoc] <;>
      apply applyHeader <;> simp [Frame.flag] <;> omega

def guarded {α : Type} (raw : List Nat) (read : List Nat → Option α) :=
  if Minimum.header raw then read raw else none

def step (k : Kind) (crc : Bool) (w z : Nat) (raw : List Nat) :=
  guarded raw (fun src => Fixed.replay k crc w z src k crc)

end Cells.Admission

#print axioms Cells.Admission.linkBytes
#print axioms Cells.Admission.header


namespace Cells.Dense
open Weight Reindex

-- Keep an array for in-range lookups, updating the same fallback function
-- as the original model so equality is total even outside the table.
structure Map where
  entries : Array Nat
  fallback : Weights

def read (m : Map) (i : Nat) := match m.entries[i]? with | some a => a | none => m.fallback i
def build (n : Nat) (f : Weights) : Map := ⟨((List.range n).map f).toArray,f⟩
def put (m : Map) (i x : Nat) : Map :=
  ⟨m.entries.setIfInBounds i x,Weight.put m.fallback i x⟩

theorem buildEq (n : Nat) (f : Weights) : read (build n f) = f := by
  funext i
  by_cases h : i < n <;> simp [read,build,h]

theorem putEq (m : Map) (i x : Nat) : read (put m i x) = Weight.put (read m) i x := by
  funext j
  by_cases eq : i = j
  · subst j
    by_cases h : i < m.entries.size <;>
      simp [read,put,Weight.put,h]
  simp [read,put,Weight.put,eq,Ne.symm eq]

def row (cs : Array Record) (f : Weights) (i : Nat) :=
  Import.changeRefs f (cs[i]?.getD ⟨false,false,[],[]⟩)

def assign (cs : Array Record) (i : Nat) (m : Map) :=
  let f := read m
  let a := row cs f i
  let chosen := (List.range cs.size).find? (fun j => decide (i < j ∧ a = row cs f j))
  put m i (match chosen with | none => i | some j => f j)

theorem assignEq (cs : List Record) (i : Nat) (m : Map) :
    read (assign cs.toArray i m) = Import.assignKey cs i (read m) := by
  simp only [assign,putEq,Import.assignKey,Import.pick,
    row,List.size_toArray,List.getElem?_toArray]
  rfl

theorem foldEq (cs : List Record) (xs : List Nat) (m : Map) :
    read (xs.foldr (assign cs.toArray) m) = xs.foldr (Import.assignKey cs) (read m) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.foldr_cons,assignEq,ih]

def prepare (cs : List Record) :=
  let n := cs.length
  let ids := List.range n
  let m := ids.foldr (assign cs.toArray) (build n id)
  let xs := ids.filter (fun i => read m i == i)
  let t := ids.map (fun i => (i,xs.idxOf (read m i)))
  (t,xs.map (fun i => move t (Visit.cell cs i)))

theorem prepareEq (cs : List Record) : prepare cs = Import.prepare cs := by
  simp only [prepare,Import.prepare,foldEq,buildEq,Weight.rightEq,Weight.readCache]

-- Keep Weight.partition unchanged and update each heavy reference in
-- occurrence order, even when a child appears more than once.
def trim (d : Nat) : Map → Nat → List Nat → Map
  | m, _, [] => m
  | m, a, i::xs => trim d (put m i (min (read m i) (a/d))) (a+1) xs

theorem trimEq (d : Nat) (m : Map) (a : Nat) (xs : List Nat) :
    read (trim d m a xs) = Weight.trim d (read m) a xs := by
  induction xs generalizing m a with
  | nil => rfl
  | cons i xs ih => simp only [trim,Weight.trim,ih,putEq]

def restrict (cs : List Record) (m : Map) (i : Nat) :=
  let xs := Visit.edges cs i
  let (cost,heavy) := Weight.partition (read m) xs.length 63 xs
  trim heavy.length m (63-cost) heavy

theorem restrictEq (cs : List Record) (m : Map) (i : Nat) :
    read (restrict cs m i) = Weight.restrict cs (read m) i := by
  simp only [restrict,Weight.restrict,Weight.limit,trimEq]

def seed (cs : List Record) (i : Nat) (m : Map) :=
  put m i (min 255 (1 + total (read m) (Visit.edges cs i)))

def settle (cs : List Record) (i : Nat) (m : Map) :=
  let sum := 1 + total (read m) (Visit.edges cs i)
  put m i (if sum ≤ read m i then sum else 0)

theorem right (xs : List Nat) (m : Map) (f : Nat → Map → Map)
    (g : Nat → Weights → Weights) (eq : ∀ i c, read (f i c) = g i (read c)) :
    read (xs.foldr f m) = xs.foldr g (read m) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.foldr_cons,eq,ih]

theorem left (cs : List Record) (xs : List Nat) (m : Map) :
    read (xs.foldl (restrict cs) m) = xs.foldl (Weight.restrict cs) (read m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons i xs ih => simp only [List.foldl_cons,ih,restrictEq]

def weights (cs : List Record) :=
  let xs := List.range cs.length
  let a := xs.foldr (seed cs) (build cs.length (fun _ => 0))
  let b := xs.foldl (restrict cs) a
  xs.foldr (settle cs) b

theorem weightsEq (cs : List Record) : read (weights cs) = (Weight.stages cs).2.2 := by
  have first := fun (i : Nat) (c : Map) =>
    show read (seed cs i c) = Weight.seed cs i (read c) by simp only [seed,Weight.seed,putEq]
  have last := fun (i : Nat) (c : Map) =>
    show read (settle cs i c) = Weight.settle cs i (read c) by simp only [settle,Weight.settle,putEq]
  simp only [weights,Weight.stagesEq,Weight.final,Weight.caps,Weight.initial,
    right _ _ _ _ last,left,right _ _ _ _ first,buildEq]

def fast (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :=
  let (ps,es) := Import.post cs rs
  let (t,ds) := prepare es
  let m := weights ds
  Visit.encode ds (ps.map (slot t)) (fun i => read m i == 0) k crc

theorem fastEq (cs : List Record) (rs : List Nat) (k : Frames.Kind) (crc : Bool) :
    fast cs rs k crc = Fixed.fast cs rs k crc := by
  simp only [fast,Fixed.fast,prepareEq,weightsEq]

def replay (k : Frames.Kind) (crc : Bool) (w z : Nat) (src : List Nat)
    (out : Frames.Kind) (check : Bool) :=
  (Frames.read k crc w z src).map (fun q => fast q.2 q.1 out check)

theorem replayEq (k : Frames.Kind) (crc : Bool) (w z : Nat) (src : List Nat)
    (out : Frames.Kind) (check : Bool) :
    replay k crc w z src out check = Fixed.replay k crc w z src out check := by
  simp only [replay,Fixed.replay,fastEq]

def step (k : Frames.Kind) (crc : Bool) (w z : Nat) (raw : List Nat) :=
  Admission.guarded raw (fun src => replay k crc w z src k crc)

theorem stepEq (k : Frames.Kind) (crc : Bool) (w z : Nat) (raw : List Nat) :
    step k crc w z raw = Admission.step k crc w z raw := by
  simp only [step,Admission.step,replayEq]

end Cells.Dense

#print axioms Cells.Dense.buildEq
#print axioms Cells.Dense.putEq
#print axioms Cells.Dense.assignEq
#print axioms Cells.Dense.foldEq
#print axioms Cells.Dense.prepareEq
#print axioms Cells.Dense.trimEq
#print axioms Cells.Dense.restrictEq
#print axioms Cells.Dense.right
#print axioms Cells.Dense.left
#print axioms Cells.Dense.weightsEq
#print axioms Cells.Dense.fastEq
#print axioms Cells.Dense.replayEq
#print axioms Cells.Dense.stepEq


namespace Cells.Predict
open Reindex Visit Frames

-- Before weights, reordering, headers, index tables and checksums,
-- decide whether the canonical output will clear the whole-frame gate.
def sizeOK (ss : List Nat) (ds : List Record) :=
  let w := Width.digits (max ds.length ss.length)
  decide ((ds.length-1)*w ≤
    (ds.map (fun c => c.payload.length)).sum + (ds.flatMap Record.refs).length*w)

def after (cs : List Record) (rs : List Nat) :=
  let (ps,es) := Import.post cs rs
  let (t,ds) := Dense.prepare es
  sizeOK (ps.map (slot t)) ds

theorem afterEq (cs : List Record) (rs : List Nat) :
    after cs rs = sizeOK (Import.load cs rs).1 (Import.load cs rs).2 := by
  simp only [after,Dense.prepareEq,Import.prepareEq,Import.load,Import.merge]

variable {cs : List Record} {rs : List Nat} {w z : Nat} {k : Kind}

theorem gate (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (fit : fits k w z rs cs) (crc : Bool) :
    Minimum.header (Dense.fast cs rs k crc) = after cs rs := by
  rw [Dense.fastEq,Fixed.fastEq,afterEq]
  have h := Import.postValid v p r ne
  have a := Import.loaded h
  have ready := transfers a (transfers h fit)
  have roots := Graph.rootedIff.mp (Graph.targetRoots a)
  let q := Import.load cs rs
  let zero := Weight.labels q.2
  let pair := reorder q.2 q.1 zero
  have cert := certificate a.dst a.dstPlain roots.2 roots.1 zero
  have alive := nonempty a.dst roots.2 roots.1 zero
  have use := Width.usable cert ready alive
  have count : pair.2.length = q.2.length := by
    simp only [pair,reorder,rewrite,List.length_map]
    exact (Early.permutation a zero).length_eq.trans List.length_range
  have slots : pair.1.length = q.1.length := by simp [pair,reorder]
  let u := (Width.selected k pair.1 pair.2).1
  have ew : u = Width.digits (max q.2.length q.1.length) := by
    simp only [u,Width.selected,count,slots]
  have bytes : body u pair.2 = body u q.2 := bodyEq cert count u
  have size : 0 < pair.2.length := alive
  refine (Admission.header use crc).trans ?_
  change decide (0 < pair.2.length ∧ Minimum.required pair.2.length u ≤ body u pair.2) =
    sizeOK q.1 q.2
  rw [Bool.eq_iff_iff,decide_eq_true_eq,sizeOK,decide_eq_true_eq,bytes,bodyLength,Admission.linkBytes]
  unfold Minimum.required
  rw [ew,count]
  omega

theorem criterion (v : Depth.Valid cs) (p : Depth.Plain cs) (r : starts cs rs)
    (ne : rs ≠ []) (fit : fits k w z rs cs) (crc : Bool)
    (hash : Roots.Hash) (b : Nat) (yes : Graph.judge rs cs b = some true) :
    let a := Fixed.widths k cs rs
    let dst := Dense.fast cs rs k crc
    let accept := after cs rs
    Admission.guarded dst (Frames.read k crc a.1 a.2) =
      (if accept then some (Fixed.canonical cs rs) else none) ∧
    Admission.guarded dst (approved k crc a.1 a.2 b hash) =
      (if accept then some (rs.map (Depth.value cs hash)) else none) ∧
    Dense.step k crc a.1 a.2 dst = (if accept then some dst else none) := by
  simp only [Dense.stepEq,Admission.step,Admission.guarded,gate v p r ne fit crc]
  simp only [Dense.fastEq,Fixed.fastEq,Fixed.replayEq]
  by_cases ok : after cs rs = true
  · simp only [ok,ite_true]
    exact ⟨Fixed.readBack v p r ne k crc w z fit,
      Import.ordered v p r ne k crc w z fit hash b yes,Fixed.idempotent v p r ne k crc w z fit⟩
  simp [ok]

end Cells.Predict

#print axioms Cells.Predict.afterEq
#print axioms Cells.Predict.gate
#print axioms Cells.Predict.criterion
