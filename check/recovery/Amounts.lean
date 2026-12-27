import ValueFlow
import BurnFlow

namespace PairedHistory.Readback.Inclusion.ValueFlow

-- ValueFlow.validate on decoded native amounts, before mint policy.
def valid (bits a b c d mint f g h i burn : Nat) :=
  same bits a [b,c,d,mint,f] g [h,i,burn]

theorem conserved (bits a b c d mint f g h i burn : Nat)
    (left : a+b+c+d+mint+f < 2^bits)
    (right : g+h+i+burn < 2^bits) :
    valid bits a b c d mint f g h i burn = true ↔
      a+b+c+d+mint+f = g+h+i+burn := by
  simp only [valid, sameIff, List.sum_cons, List.sum_nil, Nat.add_zero, ← Nat.add_assoc]
  simp [left,right]

theorem common (a b c d mint f g h i burn : Nat)
    (left : a+b+c+d+mint+f < 2^120)
    (right : g+h+i+burn < 2^120) :
    valid 120 a b c d mint f g h i burn = true ↔
      valid 256 a b c d mint f g h i burn = true := by
  rw [conserved _ _ _ _ _ _ _ _ _ _ _ left right,
      conserved _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]

def full (bits mint burn : Nat) (e : Entry) :=
  valid bits e.prior.accounts e.incoming e.fee.imported e.fee.reward mint e.fee.recovered
    e.next.accounts e.outgoing e.fee.collected burn

def gross (e : Entry) :=
  Carry.cost e.fee.ordered + e.fee.imported + e.fee.reward + e.fee.inward

-- Only fee loss reduces collection. Both components enter the block burn.
def settle (bits mint loss other : Nat) (e : Entry) :=
  full bits mint (loss+other) e && feesMatch bits e && decide (e.fee.collected+loss = gross e)

def fits (bits mint burn : Nat) (e : Entry) :=
  e.prior.accounts + e.incoming + e.fee.imported + e.fee.reward + mint + e.fee.recovered < 2^bits ∧
  e.next.accounts + e.outgoing + e.fee.collected + burn < 2^bits ∧
  e.fee.collected + e.prior.fees < 2^bits ∧ e.fee.recovered + e.next.fees < 2^bits

theorem zero (bits : Nat) (p : Point) (e : Entry)
    (labels : e.prior = p ∧ e.next.height = p.height+1 ∧
      e.fee.prior = p.fees ∧ e.fee.final = e.next.fees) :
    settle bits 0 0 0 e = true ↔ update bits p e = some e.next := by
  simp only [settle,full,valid,update,feesMatch,balanced,gross,Bool.and_eq_true,
    Nat.add_zero]
  grind

theorem ledger (bits mint loss other : Nat) (e : Entry) :
    settle bits mint loss other e = true ↔
      fits bits mint (loss+other) e ∧ e.fee.collected+loss = gross e ∧
      e.fee.collected + e.prior.fees = e.fee.recovered + e.next.fees ∧
      value e.prior + e.incoming + e.fee.imported + e.fee.reward + mint =
        value e.next + e.outgoing + loss + other := by
  simp only [settle,full,valid,feesMatch,sameIff,Bool.and_eq_true,decide_eq_true_eq,
    List.sum_cons,List.sum_nil,value,fits]
  omega

theorem widths (mint loss other : Nat) (e : Entry) (h : fits 120 mint (loss+other) e) :
    settle 120 mint loss other e = true ↔ settle 256 mint loss other e = true := by
  have wide : fits 256 mint (loss+other) e := by unfold fits at *; omega
  rw [ledger, ledger, and_iff_right h, and_iff_right wide]

theorem accounts (bits mint loss other : Nat) (e : Entry)
    (net : e.fee.collected+loss = gross e) :
    settle bits mint loss other e = true ↔
      fits bits mint (loss+other) e ∧ feesMatch bits e = true ∧
      e.prior.accounts + e.incoming + mint + e.fee.recovered =
        e.next.accounts + e.outgoing + Carry.cost e.fee.ordered + e.fee.inward + other := by
  rw [ledger]
  simp only [feesMatch,sameIff,List.sum_cons,List.sum_nil,value,fits]
  unfold gross at *
  omega

theorem closing (n d : BitVec 32) (a b f c r : BitVec 120) (e : Entry)
    (mint loss other : Nat) (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat)
    (small : n.toNat ≤ 256) (sub : c.toNat ≤ f.toNat) (bound : gross e < 2^120)
    (fields : a.toNat = Carry.cost e.fee.ordered ∧ b.toNat = e.fee.inward ∧
      f.toNat = e.fee.imported ∧ r.toNat = e.fee.reward)
    (observed : BurnFlow.Flow.expected n d a b f c r = some (loss,e.fee.collected)) :
    BurnFlow.Flow.closing n d a b f c r = some (loss,e.fee.collected) ∧
    (settle 120 mint loss other e = true ↔
      fits 120 mint (loss+other) e ∧ feesMatch 120 e = true ∧
      e.prior.accounts + e.incoming + mint + e.fee.recovered =
        e.next.accounts + e.outgoing + Carry.cost e.fee.ordered + e.fee.inward + other) := by
  have eq : gross e = a.toNat+f.toNat+r.toNat+b.toNat := by unfold gross; omega
  obtain ⟨x,y,hk,hx,_,_,hs⟩ := BurnFlow.Flow.net n d a b f c r pos half small sub (eq ▸ bound)
  rw [observed] at hx
  have samePair := Option.some.inj hx
  exact ⟨by rw [hk,samePair],accounts _ _ _ _ _ (by rw [eq]; grind)⟩

namespace Examples
private def sample : Entry :=
  ⟨⟨0,"m0","s0",100,3⟩,⟨1,"m1","s1",100,8⟩,5,5,⟨[("t",1)],3,8,7,2,1,4,3⟩,[],[]⟩
private def changed (a v : Nat) := {sample with next := {sample.next with accounts := a, fees := v}}

#guard BurnFlow.Flow.expected 1 2 1 1 3 1 4 == some (2,sample.fee.collected)
#guard BurnFlow.Flow.closing 1 2 1 1 3 1 4 == some (2,sample.fee.collected)
#guard settle 120 0 2 0 sample
#guard settle 256 0 2 0 sample
#guard ¬ settle 120 0 0 2 sample
#guard settle 120 0 2 1 (changed 99 8)
#guard settle 120 1 2 0 (changed 101 8)
#guard settle 120 1 2 1 sample
#guard ¬ settle 120 1 2 0 sample
#guard full 120 0 2 (changed 100 9)
#guard ¬ settle 120 0 2 0 (changed 100 9)
#guard ¬ valid 120 (2^120-1) 0 0 0 1 0 (2^120-1) 0 0 1
#guard valid 256 (2^120-1) 0 0 0 1 0 (2^120-1) 0 0 1
end Examples

end PairedHistory.Readback.Inclusion.ValueFlow

#print axioms PairedHistory.Readback.Inclusion.ValueFlow.conserved
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.common
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.zero
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.ledger
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.widths
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.accounts
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.closing
