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
