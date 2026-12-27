namespace ReplayVarLoad
open Machine
open ReplayStore (Out)
open Machine.Numbers
def blocks (m : Nat) (bs : List Nat) : List Int :=
  (List.range m).map fun j => Int.ofNat (big ((bs.drop (8*j)).take 8))

theorem blocksOK (m pad high : Nat) (bs : List Nat) (h : binary bs) (len : 8*m ≤ bs.length) :
    lowBytes (m+pad) (high * 256^m + big (bs.take (8*m))) =
      (blocks m bs).reverse ++ lowBytes pad high := by
  induction m with
  | zero => simp [blocks,big]
  | succ m ih =>
    have a : ((bs.drop (8*m)).take 8).length = 8 := by simp;omega
    have b := bigBound _ (binaryTake (binaryDrop h (8*m)) 8)
    rw [a] at b
    have l : big ((bs.drop (8*m)).take 8) < 256 := b
    have eq : blocks (m+1) bs = blocks m bs ++ [Int.ofNat (big ((bs.drop (8*m)).take 8))] := by
      simp [blocks,List.range_succ]
    rw [Nat.succ_add,lowStep,Nat.mul_succ,List.take_add,bigAppend,a,Nat.pow_succ,
      ←Nat.mul_assoc,←Nat.add_assoc,show (2:Nat)^8 = 256 by decide,←Nat.add_mul,eq,List.reverse_append]
    have aux (z a : Nat) (v : a < 256) : (z*256+a)%256 = a ∧ (z*256+a)/256 = z := by omega
    rw [(aux _ _ l).1,(aux _ _ l).2,ih (by omega)]
    rfl

def hi (p : Nat) (neg : Bool) := if neg then 256^p - 1 else 0

theorem hiOK (p : Nat) (neg : Bool) :
    lowBytes p (hi p neg) = List.replicate p (if neg then 255 else 0) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [lowStep,List.replicate_succ,←ih]
    have h : 0 < 256^p := Nat.pow_pos (by decide)
    cases neg
    · simp [hi]
    · unfold hi
      simp only [ite_true,Nat.pow_succ]
      rw [show (256^p*256-1)%256 = 255 by omega,show (256^p*256-1)/256 = 256^p-1 by omega]
      rfl

def sign (sg : Bool) (m : Nat) (bs : List Nat) :=
  sg && m > 0 && bs.head? == some 1

theorem low (sg : Bool) (m : Nat) (bs : List Nat) (h : binary bs) (len : 8*m ≤ bs.length) :
    value false sg (8*m) bs =
      Int.ofNat (big (bs.take (8*m))) - if sign sg m bs then 256^m else 0 := by
  have z : 8*m - bs.length = 0 := by omega
  cases sg
  · simp [value,sign,z]
  cases m with
  | zero => simp [value,sign,z]
  | succ m =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have bh : b < 2 := h b (by simp)
      have hh : binary bs := fun a p => h a (by simp [p])
      have l : 8*m+7 ≤ bs.length := by simp at len;omega
      have t := bigBound _ (binaryTake hh (8*m+7))
      have f : (bs.take (8*m+7)).length = 8*m+7 := by simp [l]
      rw [f] at t
      have e : big ((b::bs).take (8*(m+1))) =
          b*2^(8*m+7) + big (bs.take (8*m+7)) := by
        rw [show 8*(m+1) = 8*m+7+1 by omega,List.take_succ_cons,
          show b::bs.take (8*m+7) = [b] ++ bs.take (8*m+7) by rfl,bigAppend,f]
        simp [big]
      have pow : (256:Int)^(m+1) = 2*↑((2:Nat)^(8*m+7)) := by
        rw [show (256:Int) = 2^8 by decide,←Int.pow_mul,
          show 8*(m+1) = 8*m+7+1 by omega,Int.pow_succ',Int.natCast_pow]
        rfl
      simp only [value,z,Nat.pow_zero,Nat.mul_one,Literal.signed,e,show 8*(m+1)-1 = 8*m+7 by omega]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
        simp [sign,pow] <;> omega

theorem modulus (m n : Nat) (neg : Bool) (h : m ≤ 33) (u : n < 256^m) :
    (((Int.ofNat n - if neg then 256^m else 0) % 256^33).toNat) =
      hi (33-m) neg * 256^m + n := by
  have a : 0 < 256^(33-m) := Nat.pow_pos (by decide)
  have e : (256:Nat)^(33-m)*256^m = 256^33 := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  have b : (256:Nat)^m ≤ 256^33 := by
    rw [←e]; exact Nat.le_mul_of_pos_left _ a
  have p : ((256:Int)^m) = ↑((256:Nat)^m) := by rw [Int.natCast_pow]; rfl
  cases neg
  · simp [hi]; omega
  · simp only [hi,ite_true,Nat.sub_mul,Nat.one_mul,e,p,Int.ofNat_eq_natCast]
    omega

def bytesOut (sg : Bool) (m : Nat) (bs : List Nat) :=
  List.replicate (33-m) (if sign sg m bs then (255:Int) else 0) ++ blocks m bs

theorem bytesOK (sg : Bool) (m : Nat) (bs : List Nat) (h : binary bs) (len : 8*m ≤ bs.length)
    (lim : m ≤ 33) :
    bytesOut sg m bs = encode (value false sg (8*m) bs) := by
  have a := bigBound _ (binaryTake h (8*m))
  rw [List.length_take,Nat.min_eq_left len,Nat.pow_mul] at a
  have b := blocksOK m (33-m) (hi (33-m) (sign sg m bs)) bs h len
  rw [show m+(33-m) = 33 by omega,hiOK] at b
  apply List.reverse_inj.mp
  rw [low sg m bs h len,encode,modulus _ _ _ lim a]
  simpa [bytesOut,List.map_reverse,lowBytes] using b.symm

def load (sg : Bool) (w r : Nat) (bits : List Nat) : Out :=
  let m := if bits.length ≥ w then (bits.take w).foldl (fun v b => 2*v+b) 0 else 0
  let span := m*8+w
  if span > bits.length then (9,[0]) else
    (0,bytesOut sg m (bits.drop w) ++ [Int.ofNat span,Int.ofNat bits.length,0,Int.ofNat r])

theorem loadOK (sg : Bool) (w r : Nat) (bits : List Nat) (h : binary bits) (l : w ≤ 5) :
    load sg w r bits = VarInteger.read sg w r bits := by
  have a := bigBound _ (binaryTake h w)
  have pw : 2^(bits.take w).length ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by simp;omega)
  unfold load VarInteger.read
  by_cases g : bits.length ≥ w
  · simp only [ite_eq_left g,←big.eq_def,show big (bits.take w)*8+w = w+8*big (bits.take w) by omega]
    split
    · rfl
    rw [bytesOK _ _ _ (binaryDrop h w) (by simp;omega) (by omega)]
  · simp [g,show bits.length < w by omega,show w+8*big (bits.take w) > bits.length by omega]
end ReplayVarLoad
#print axioms ReplayVarLoad.blocksOK
#print axioms ReplayVarLoad.hiOK
#print axioms ReplayVarLoad.low
#print axioms ReplayVarLoad.modulus
#print axioms ReplayVarLoad.bytesOK
#print axioms ReplayVarLoad.loadOK
