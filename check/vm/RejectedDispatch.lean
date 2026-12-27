import Machine
namespace Reject
abbrev Bill := Int × Nat × Nat × Bool × List Int
def short (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[n])
def dispatch (assigned : Bool) (since version width bits g n t : Nat) (b : Bool)
    (xs : List Int) : Bill :=
  let d := Machine.decode assigned since version width bits
  let used := n+d.1
  if g < used then short used t b
  else if d.2 then (0,used,t+1,b,xs)
  else if g < used+50 then short (used+50) (t+1) b
  else (6,used+50,t+2,b,[0])

-- False denotes NOP and true denotes COMMIT in the supplied prefix.
def fee (a : Bool) := if a then 26 else 18
def run (v g : Nat) (xs : List Int) : Nat → Nat → Bool → List Bool → Bill
  | n,t,b,[] => dispatch false 0 v 0 24 g n t b xs
  | n,t,b,a::as => if g < n+fee a then short (n+fee a) t b
      else run v g xs (n+fee a) (t+1) (b || a) as

theorem rejected (assigned : Bool) (s v w bits g n t : Nat) (b : Bool) (xs : List Int)
    (disabled : assigned = false ∨ v < s) :
    dispatch assigned s v w bits g n t b xs =
      if g < n+10 then short (n+10) t b
      else if g < n+60 then short (n+60) (t+1) b
      else (6,n+60,t+2,b,[0]) := by
  have h : ¬(assigned = true ∧ s ≤ v) := by rcases disabled with h|h <;> simp_all [Nat.not_le.mpr]
  simp [dispatch,Machine.decode,h,Nat.add_assoc]

theorem prefixPaid (v g n t : Nat) (b : Bool) (xs : List Int) (pre tail : List Bool)
    (funds : n + (pre.map fee).sum ≤ g) :
    run v g xs n t b (pre ++ tail) =
    run v g xs (n+(pre.map fee).sum) (t+pre.length) (b || pre.any id) tail := by
  induction pre generalizing n t b with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons] at funds
    rw [List.cons_append,run,ite_eq_right (by omega),ih _ _ _ (by omega)]
    simp [Nat.add_left_comm, Nat.add_comm, Bool.or_assoc]

theorem firstUnpaid (v g n t : Nat) (b : Bool) (xs : List Int) (pre tail : List Bool)
    (a : Bool) (ok : n + (pre.map fee).sum ≤ g) (low : g < n + (pre.map fee).sum + fee a) :
    run v g xs n t b (pre ++ a::tail) =
      short (n+(pre.map fee).sum+fee a) (t+pre.length) (b || pre.any id) := by
  rw [prefixPaid _ _ _ _ _ _ _ _ ok,run,ite_eq_left low]

theorem receipt (v g n t : Nat) (b : Bool) (xs : List Int) (pre : List Bool)
    (ok : n + (pre.map fee).sum ≤ g) :
    let m := n + (pre.map fee).sum
    let k := t + pre.length
    let prior := b || pre.any id
    run v g xs n t b pre =
      if g < m+10 then short (m+10) k prior
      else if g < m+60 then short (m+60) (k+1) prior
      else (6,m+60,k+2,prior,[0]) := by
  have p := prefixPaid v g n t b xs pre [] ok
  rw [List.append_nil] at p
  rw [p,run,rejected _ _ _ _ _ _ _ _ _ _ (Or.inl rfl)]
end Reject
#print axioms Reject.rejected
#print axioms Reject.prefixPaid
#print axioms Reject.firstUnpaid
#print axioms Reject.receipt

namespace Reject
def encode : Bool → List Nat
  | false => [0]
  | true => [248,15]

-- The caller supplies the CP0 classification. Inspect exactly three bytes
-- at the first unsupported instruction, without executing a following tail.
def parse (invalid : Nat → Bool) : Nat → List Nat → Option (List Bool)
  | _, [] => none
  | 0, _ => none
  | k+1, 0::xs => (parse invalid k xs).map (false :: ·)
  | k+1, 248::15::xs => (parse invalid k xs).map (true :: ·)
  | _+1, a::b::c::_ => if invalid (65536*a+256*b+c) then some [] else none
  | _+1, _ => none

theorem read (invalid : Nat → Bool) (pre : List Bool) (a b c : Nat)
    (h : invalid (65536*a+256*b+c) = true)
    (noNop : a ≠ 0) (noSave : a ≠ 248 ∨ b ≠ 15) (tail : List Nat) (fuel : Nat)
    (ok : pre.length < fuel) :
    parse invalid fuel (pre.flatMap encode ++ a::b::c::tail) = some pre := by
  induction pre generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [List.flatMap_nil,List.nil_append,parse]
      all_goals first | omega | simp [h]
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have e := ih k (by simpa using ok)
      cases x <;> simp [encode,parse,e]
end Reject
#print axioms Reject.read

namespace Reject
#guard run 16 9 [] 0 0 false [] == (-14,10,2,false,[10])
#guard run 17 10 [] 0 0 false [] == (-14,60,3,false,[60])
#guard run 16 60 [] 0 0 false [] == (6,60,2,false,[0])
#guard run 17 25 [] 0 0 false [true] == (-14,26,2,false,[26])
#guard run 17 85 [] 0 0 false [true] == (-14,86,4,true,[86])
#guard run 16 86 [] 0 0 false [true] == (6,86,3,true,[0])
#guard parse (· == 0x123456) 3 [0,248,15,18,52,86,0] == some [false,true]
#guard parse (· == 0x123456) 2 [0,248,15,18,52,86] == none
end Reject

namespace Reject

-- On the supported prefix grammar, neither the error receipt nor the
-- prior commit flag depends on bytes after the unassigned instruction.
theorem fromBytes (invalid : Nat → Bool) (pre : List Bool) (a b c : Nat)
    (h : invalid (65536*a+256*b+c) = true)
    (noNop : a ≠ 0) (noSave : a ≠ 248 ∨ b ≠ 15) (tail : List Nat) (fuel : Nat)
    (ok : pre.length < fuel) (v g n t : Nat) (saved : Bool) (xs : List Int)
    (paid : n + (pre.map fee).sum ≤ g) :
    let m := n + (pre.map fee).sum
    let k := t + pre.length
    let prior := saved || pre.any id
    (parse invalid fuel (pre.flatMap encode ++ a::b::c::tail)).map (run v g xs n t saved) =
      some (if g < m+10 then short (m+10) k prior
            else if g < m+60 then short (m+60) (k+1) prior
            else (6,m+60,k+2,prior,[0])) := by
  dsimp only
  rw [read invalid pre a b c h noNop noSave tail fuel ok, Option.map_some,
    receipt v g n t saved xs pre paid]

end Reject
#print axioms Reject.fromBytes
