import Amounts

namespace PairedHistory.Readback.Inclusion.QueueValue
open ValueFlow

structure Parcel where
  msg : String
  env : String
  principal : Nat
  remaining : Nat
  created : Nat
  deriving DecidableEq

def total (xs : List Parcel) := (xs.map (fun p => p.principal + p.remaining)).sum

def principal (xs : List Parcel) := (xs.map Parcel.principal).sum

def fees (xs : List Parcel) := (xs.map Parcel.remaining).sum

theorem split (xs : List Parcel) : total xs = principal xs + fees xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,principal,fees,List.map_cons,List.sum_cons] at *
    omega

theorem amount {xs ys : List Parcel} (order : xs.Perm ys) : total xs = total ys :=
  by
    induction order with
    | nil => rfl
    | cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
    | swap => simp [total]; omega
    | trans _ _ p q => exact p.trans q

structure Delta where
  entry : Entry
  prior : List Parcel
  post : List Parcel
  kept : List Parcel
  sent : List Parcel
  removed : List Parcel
  finals : List Parcel
  instant : List String
  directFee : Nat

-- Removal is a queue event. It has no new export value.
def test (bits : Nat) (d : Delta) :=
  let e := d.entry
  settle bits 0 0 0 e &&
  decide (d.prior.Perm (d.kept ++ d.removed) ∧ d.post.Perm (d.kept ++ d.sent) ∧
    ((d.prior ++ d.sent).map Parcel.msg).Nodup ∧
    e.queued = d.post.map Parcel.msg ∧
    e.delivered.Perm (d.instant ++ d.finals.map Parcel.msg) ∧
    e.incoming = total d.finals ∧ e.outgoing = total d.sent ∧
    e.fee.inward = d.directFee + fees d.finals ∧
    e.next.height = e.prior.height + 1 ∧
    e.fee.prior = e.prior.fees ∧ e.fee.final = e.next.fees)

def before (d : Delta) := d.entry.prior.accounts + total d.prior
def after (d : Delta) := d.entry.next.accounts + total d.post
def debits (d : Delta) := Carry.cost d.entry.fee.ordered + d.directFee
def recovery (d : Delta) := d.entry.fee.recovered

theorem queue {bits d} (ok : test bits d = true) :
    (d.prior ++ d.sent).Perm (d.post ++ d.removed) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := ok.2.1.append_right d.sent
  refine h.trans (List.Perm.trans ?_ (ok.2.2.1.symm.append_right d.removed))
  rw [List.append_assoc,List.append_assoc]
  exact (List.perm_append_comm).append_left d.kept

theorem balance {bits d} (ok : test bits d = true) :
    after d + debits d + total d.removed =
    before d + recovery d + principal d.finals := by
  have q := amount (queue ok)
  simp only [total,List.map_append,List.sum_append] at q
  change total d.prior + total d.sent = total d.post + total d.removed at q
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨s,_,_,_,_,_,inc,out,fee,_⟩ := ok
  have net := ((ValueFlow.ledger _ _ _ _ _).mp s).2.1
  have e := ((ValueFlow.accounts _ _ _ _ _ net).mp s).2.2
  unfold before after debits recovery
  have r := split d.finals
  omega

def sum (f : Delta → Nat) (xs : List Delta) := (xs.map f).sum

theorem aggregate {bits : Nat} {xs : List Delta} (ok : ∀ d ∈ xs, test bits d = true) :
    sum after xs + sum debits xs + total (xs.flatMap Delta.removed) =
    sum before xs + sum recovery xs + principal (xs.flatMap Delta.finals) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have h := balance (ok d List.mem_cons_self)
    have t := ih (fun x m => ok x (List.mem_cons_of_mem _ m))
    simp only [sum,total,principal,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append] at h t ⊢
    omega

theorem closed {bits : Nat} {xs : List Delta} (ok : ∀ d ∈ xs, test bits d = true)
    (done : (xs.flatMap Delta.removed).Perm (xs.flatMap Delta.finals)) :
    sum after xs + sum debits xs + fees (xs.flatMap Delta.finals) =
    sum before xs + sum recovery xs := by
  have h := aggregate ok
  rw [amount done,split] at h
  omega

-- Unchanged and newly sent keys together cannot mask a dropped old key.
theorem retired {bits d} {p : Parcel} (ok : test bits d = true) (mem : p ∈ d.removed) :
    p ∈ d.prior ∧ p.msg ∉ d.post.map Parcel.msg := by
  have order := (queue ok).map Parcel.msg
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  have nd := order.nodup_iff.mp ok.2.2.2.1
  rw [List.map_append] at nd
  exact ⟨ok.2.1.mem_iff.mpr (List.mem_append_right _ mem),
    fun h => (List.nodup_append.mp nd).2.2 _ h _ (List.mem_map_of_mem mem) rfl⟩

abbrev State := Point × List Parcel

def funds (s : State) := s.1.accounts + total s.2

def linked : State → List Delta → State → Prop
  | s,[],u => s = u
  | s,d::ds,u => s = (d.entry.prior,d.prior) ∧ linked (d.entry.next,d.post) ds u

theorem chain {bits : Nat} {xs : List Delta} {s u : State}
    (ok : ∀ d ∈ xs, test bits d = true) (link : linked s xs u) :
    funds u + sum debits xs + total (xs.flatMap Delta.removed) =
    funds s + sum recovery xs + principal (xs.flatMap Delta.finals) := by
  induction xs generalizing s with
  | nil => simp [linked] at link; subst s; rfl
  | cons d ds ih =>
    rw [linked] at link
    obtain ⟨rfl,rest⟩ := link
    have a := balance (ok d List.mem_cons_self)
    have b := ih (fun x m => ok x (List.mem_cons_of_mem _ m)) rest
    simp only [before,after,funds,sum,total,principal,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.map_append,List.sum_append] at a b ⊢
    omega

theorem pair {bits : Nat} {xs ys : List Delta} {s u v w : State}
    (ok : ∀ d ∈ xs ++ ys, test bits d = true) (a : linked s xs u) (b : linked v ys w)
    (done : ((xs++ys).flatMap Delta.removed).Perm ((xs++ys).flatMap Delta.finals)) :
    funds u + funds w + sum debits (xs++ys) + fees ((xs++ys).flatMap Delta.finals) =
    funds s + funds v + sum recovery (xs++ys) := by
  have l := chain (fun d h => ok d (List.mem_append_left _ h)) a
  have r := chain (fun d h => ok d (List.mem_append_right _ h)) b
  have h := amount done
  rw [split ((xs++ys).flatMap Delta.finals)] at h
  simp only [sum,total,principal,List.flatMap_append,List.map_append,List.sum_append] at l r h ⊢
  omega

namespace Examples

private def paid : Parcel := ⟨"o","e",7,2,10⟩
private def held : Parcel := ⟨"k","h",8,1,11⟩
private def added : Parcel := ⟨"n","f",4,1,20⟩
private def row : Entry :=
  ⟨⟨0,"b0","s0",10,2⟩,⟨1,"b1","s1",11,5⟩,9,5,
   ⟨[("t",1)],2,5,3,0,2,0,0⟩,["o"],["k","n"]⟩
private def sample : Delta :=
  ⟨row,[paid,held],[held,added],[held],[added],[paid],[paid],[],0⟩
private def changed := { sample with finals := [{ paid with env := "other" }] }

#guard test 120 sample
#guard test 256 sample
#guard !test 4 sample
#guard !test 120 { sample with removed := [] }
#guard !test 120 { sample with sent := [] }
#guard !test 120 { sample with kept := [] }
#guard !test 120 { sample with entry := { row with queued := ["n","k"] } }
#guard !test 120 { sample with directFee := 1 }
#guard decide (sample.removed.Perm sample.finals)
#guard test 120 changed
#guard !decide (changed.removed.Perm changed.finals)

end Examples

end PairedHistory.Readback.Inclusion.QueueValue
#print axioms PairedHistory.Readback.Inclusion.QueueValue.split
#print axioms PairedHistory.Readback.Inclusion.QueueValue.amount
#print axioms PairedHistory.Readback.Inclusion.QueueValue.queue
#print axioms PairedHistory.Readback.Inclusion.QueueValue.balance
#print axioms PairedHistory.Readback.Inclusion.QueueValue.aggregate
#print axioms PairedHistory.Readback.Inclusion.QueueValue.closed
#print axioms PairedHistory.Readback.Inclusion.QueueValue.retired
#print axioms PairedHistory.Readback.Inclusion.QueueValue.chain
#print axioms PairedHistory.Readback.Inclusion.QueueValue.pair
