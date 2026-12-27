import UnsignedWord
import Fees
namespace FeeCommand
open Transfer
abbrev Receipt := Nat × Nat × Nat
def ceil (x : Nat) := if x = 0 then 0 else (x-1)/65536+1
def cap (x : Nat) := if x > 18446744073709551615 then 18446744073709551616 else x
def forward (l b c n m : Nat) := ceil (b*m+c*n)+l
def rent (b c n m t o : Nat) := ceil ((b*m+c*n)*t)+o
def pack (x : Nat) (s : Nat := 0) : Receipt := (x,s,cap x)
def raw : List Nat → Option Receipt
  | [0,lump,bit,cell,frac,cells,bits] =>
    if frac <= 65535 ∧ cells <= 4294967295 ∧ bits <= 4294967295 then
      let fee := forward lump bit cell cells bits
      if fee ≥ 5192296858534827628530496329220096 then none else some (pack fee (fee*frac/65536))
    else none
  | [1,l,f,p,u] => some (pack (if u ≤ l then f else ceil ((u-l)*p)+f))
  | [2,bit,cell,cells,bits,seconds,owed] =>
    if cells <= 4294967295 ∧ bits <= 4294967295 ∧ seconds <= 4294967295 then
      if bit ≥ 9223372036854775808 ∨ cell ≥ 9223372036854775808 then none else some (pack (rent bit cell cells bits seconds owed))
    else none
  | [3,hi,lo] => some (pack (ceil ((hi <<< 64) ||| lo)))
  | _ => none

def spec : List Nat → Option Receipt
  | [0,l,b,c,f,n,m] =>
    let price : MsgPrices := ⟨l,b,c,f⟩
    let x := price.forward ⟨n,m⟩
    if f < 2^16 ∧ n < 2^32 ∧ m < 2^32 then some (x,price.first x,min x (2^64)) else none
  | [1,l,f,p,u] =>
    let x := GasPrices.fee ⟨l,f,p⟩ u
    some (x,0,min x (2^64))
  | [2,b,c,n,m,t,o] =>
    let x := RentPrices.due ⟨b,c⟩ ⟨n,m⟩ t o
    if n < 2^32 ∧ m < 2^32 ∧ t < 2^32 ∧ b < 2^63 ∧ c < 2^63 then
      some (x,0,min x (2^64)) else none
  | [3,h,l] =>
    let x := shiftUp (h*2^64+l)
    some (x,0,min x (2^64))
  | _ => none

theorem ceilEq (n : Nat) : ceil n = shiftUp n := FeeCheck.alternate n
theorem capEq (n : Nat) : cap n = min n (2^64) := by unfold cap;split <;> omega

theorem bound {l b c n m : Nat} (hl : l < 2^64) (hb : b < 2^64)
    (hc : c < 2^64) (hn : n < 2^32) (hm : m < 2^32) :
    forward l b c n m < 2^112 := by
  have a := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hm)
  have d := Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hn)
  rw [forward,ceilEq,shiftUp]
  omega

theorem join (h l : Nat) (ok : l < 2^64) :
    (h <<< 64 ||| l) = h*2^64+l := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt ok,Nat.shiftLeft_eq]

theorem forwardEq (l b c f n m : Nat) (hl : l < 2^64) (hb : b < 2^64)
    (hc : c < 2^64) : raw [0,l,b,c,f,n,m] = spec [0,l,b,c,f,n,m] := by
  rw [raw,spec]
  split
  next h =>
    have small := bound hl hb hc (show n < 2^32 by omega) (show m < 2^32 by omega)
    have ok : f < 2^16 ∧ n < 2^32 ∧ m < 2^32 := by omega
    have x : ¬ forward l b c n m ≥ 5192296858534827628530496329220096 := by omega
    simp only [ite_eq_right x,ite_eq_left ok]
    simp only [pack,capEq,forward,ceilEq,MsgPrices.forward,MsgPrices.first]
    rw [Nat.add_comm _ l]
  next => simp only;split <;> first | rfl | omega

theorem gasEq (l f p u : Nat) : raw [1,l,f,p,u] = spec [1,l,f,p,u] := by
  simp only [raw,spec,pack,capEq,ceilEq,GasPrices.fee]
  rw [Nat.mul_comm _ p,Nat.add_comm _ f]

theorem rentEq (b c n m t o : Nat) : raw [2,b,c,n,m,t,o] = spec [2,b,c,n,m,t,o] := by
  simp only [raw,spec,pack,capEq,rent,ceilEq,RentPrices.due]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem exact (xs : List Nat) (w : ∀ x ∈ xs, x < 2^64) : raw xs = spec xs := by
  unfold raw
  split
  · exact forwardEq _ _ _ _ _ _ (w _ (by simp)) (w _ (by simp)) (w _ (by simp))
  · exact gasEq _ _ _ _
  · exact rentEq _ _ _ _ _ _
  · rename_i h l
    simp [spec,pack,capEq,ceilEq,join h l (w l (by simp))]
  · unfold spec;split <;> grind

abbrev Text := List String
abbrev Line := String × Receipt
abbrev Run := Bool × List Line
def decimal := UnsignedWord.read 64

def size (k : Nat) : Nat := if k = 0 ∨ k = 2 then 7 else if k = 1 then 5 else 3

def checked (impl : List Nat → Option Receipt) (nums : List Nat) : Option Receipt :=
  if nums.all (· < 2^64) then impl nums else none

def parse (impl : List Nat → Option Receipt) : Text → Option (Line × Text)
  | key::kind::tail =>
    match decimal kind with
    | none => none
    | some k =>
      let input := kind::tail
      if size k ≤ input.length then do
        let nums ← (input.take (size k)).mapM decimal
        let out ← impl nums
        return ((key,out),input.drop (size k))
      else none
  | _ => none

def next (impl : List Nat → Option Receipt) := parse (checked impl)

def consume (read : Text → Option (Line × Text)) : Nat → Text → Run
  | _,[] => (true,[])
  | 0,_ => (false,[])
  | n+1,k::rest =>
    match read (k::rest) with
    | none => (false,[])
    | some (a,xs) =>
      let z := consume read n xs
      (z.1,a::z.2)

theorem checkedEq : checked raw = checked spec := by
  funext ns
  unfold checked
  split
  next h => exact FeeCommand.exact ns (by simpa using h)
  rfl

def stream (impl : List Nat → Option Receipt) := consume (next impl)

theorem nextEq : next raw = next spec := congrArg parse checkedEq

theorem streamEq (n : Nat) (xs : Text) : stream raw n xs = stream spec n xs :=
  congrArg (fun reader => consume reader n xs) nextEq

inductive Frames : Text → List Line → Text → Prop where
  | stop (xs : Text) : Frames xs [] xs
  | more {xs ys zs row rows} : next spec xs = some (row,ys) →
    Frames ys rows zs → Frames xs (row::rows) zs

theorem retained {xs rows tail} (r : Frames xs rows tail) (fuel : Nat) :
    stream raw (rows.length+fuel) xs =
      let z := stream spec fuel tail
      (z.1,rows ++ z.2) := by
  rw [streamEq]
  unfold stream
  induction r with
  | stop => simp
  | @more xs ys zs row rows h _ ih =>
    cases xs with
    | nil => simp [next,parse] at h
    | cons k rest =>
      rw [List.length_cons,Nat.succ_add,consume,h]
      simp [ih]

theorem short (key kind : String) (tail : Text) (k : Nat)
    (h : decimal kind = some k) (cut : (kind::tail).length < size k) :
    next spec (key::kind::tail) = none := by
  simp only [next,parse,h,ite_eq_right (Nat.not_le.mpr cut)]

theorem reject {xs rows key more} (r : Frames xs rows (key::more))
    (bad : next spec (key::more) = none) (fuel : Nat) :
    stream raw (rows.length+(fuel+1)) xs = (false,rows) := by
  rw [retained r]
  simp [stream,consume,bad]
end FeeCommand

namespace FeeCommand
theorem decreases {xs ys line} (h : next spec xs = some (line,ys)) :
    ys.length < xs.length := by
  match xs with
  | [] | [_] => contradiction
  | key::kind::rest =>
    simp only [next,parse] at h
    split at h
    · contradiction
    · split at h
      · simp [Option.bind_eq_some_iff] at h
        obtain ⟨_,_,_,_,_,_,_,eq⟩ := h
        rw [← eq]
        simp only [List.length_drop,List.length_cons]
        omega
      · contradiction

theorem stable (xs : Text) (n m : Nat) (a : xs.length ≤ n) (b : xs.length ≤ m) :
    stream spec n xs = stream spec m xs := by
  induction n generalizing xs m with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e,stream,consume]
  | succ n ih =>
    cases xs with
    | nil => simp [stream,consume]
    | cons k rest =>
      cases m with
      | zero => simp at b
      | succ m =>
        simp only [stream,consume]
        cases e : next spec (k::rest) with
        | none => rfl
        | some z =>
          obtain ⟨l,ys⟩ := z
          have d := decreases e
          simp only [List.length_cons] at a b d
          have z := ih ys m (by omega) (by omega)
          unfold stream at z
          simp [z]

theorem typedRow (key kind : String) (tail : Text) (k : Nat)
    (kindOk : decimal kind = some k)
    (enough : size k ≤ (kind::tail).length) (ns : List Nat)
    (words : UnsignedWord.tokens 64 ((kind::tail).take (size k)) ns) :
    next raw (key::kind::tail) =
      (checked spec ns).map (fun receipt => ((key,receipt),(kind::tail).drop (size k))) := by
  have h : ((kind::tail).take (size k)).mapM decimal = some ns :=
    (UnsignedWord.tokensIff ..).mpr words
  rw [nextEq]
  simp only [List.length_cons] at enough
  simp [next,parse,kindOk,enough,h]
  cases checked spec ns <;> rfl

theorem rejectToken {xs rows key kind tail k token}
    (r : Frames xs rows (key::kind::tail)) (fuel : Nat)
    (kindOk : decimal kind = some k) (mem : token ∈ (kind::tail).take (size k))
    (bad : decimal token = none) :
    stream raw (rows.length+(fuel+1)) xs = (false,rows) := by
  apply reject r
  have h : ((kind::tail).take (size k)).mapM decimal = none :=
    UnsignedWord.badToken (bits:=64) mem bad
  simp only [next,parse,kindOk]
  split <;> simp [h]

#guard stream raw 8 ["id","3","0","1","key","3","0","1_0"] ==
  (false,[("id",1,0,1)])
#guard stream raw 4 ["1_0","+03","00","+00010"] == (true,[("1_0",1,0,1)])
end FeeCommand
#print axioms FeeCommand.ceilEq
#print axioms FeeCommand.capEq
#print axioms FeeCommand.bound
#print axioms FeeCommand.join
#print axioms FeeCommand.forwardEq
#print axioms FeeCommand.gasEq
#print axioms FeeCommand.rentEq
#print axioms FeeCommand.exact
#print axioms FeeCommand.checkedEq
#print axioms FeeCommand.nextEq
#print axioms FeeCommand.streamEq
#print axioms FeeCommand.retained
#print axioms FeeCommand.short
#print axioms FeeCommand.reject
#print axioms FeeCommand.decreases
#print axioms FeeCommand.stable
#print axioms FeeCommand.typedRow
#print axioms FeeCommand.rejectToken
