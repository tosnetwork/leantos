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
