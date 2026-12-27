import Inclusion

namespace PairedHistory.Readback.Inclusion.ValueFlow

-- Native currency only. The width bounds accumulated sums after decoding.
def sum (bits : Nat) (a : Nat) : List Nat → Option Nat
  | [] => if a < 2^bits then some a else none
  | x::xs => if a+x < 2^bits then sum bits (a+x) xs else none

theorem total (bits a : Nat) (xs : List Nat) :
    sum bits a xs = if a+xs.sum < 2^bits then some (a+xs.sum) else none := by
  induction xs generalizing a with
  | nil => by_cases h : a < 2^bits <;> simp [sum,h]
  | cons x xs ih =>
    rw [sum,List.sum_cons,← Nat.add_assoc]
    split
    · exact ih _
    · rw [ite_eq_right (by omega)]

def same (bits a : Nat) (xs : List Nat) (b : Nat) (ys : List Nat) :=
  match sum bits a xs, sum bits b ys with
  | some x, some y => x == y
  | _,_ => false

theorem sameIff (bits a b : Nat) (xs ys : List Nat) :
    same bits a xs b ys = true ↔
    a+xs.sum < 2^bits ∧ b+ys.sum < 2^bits ∧ a+xs.sum = b+ys.sum := by
  simp only [same,total]
  by_cases x : a+xs.sum < 2^bits <;> by_cases y : b+ys.sum < 2^bits <;> simp [x,y]

-- Entries have no mint or burn component. A decoder must check this restriction.
def balanced (bits : Nat) (e : Entry) :=
  same bits e.prior.accounts
    [e.incoming,e.fee.imported,e.fee.reward,0,e.fee.recovered]
    e.next.accounts [e.outgoing,e.fee.collected,0]

def room (bits : Nat) (e : Entry) :=
  e.prior.accounts + e.incoming + e.fee.imported + e.fee.reward + e.fee.recovered < 2^bits ∧
  e.next.accounts + e.outgoing + e.fee.collected < 2^bits ∧
  e.fee.collected + e.prior.fees < 2^bits ∧ e.fee.recovered + e.next.fees < 2^bits

def update (bits : Nat) (p : Point) (e : Entry) : Option Point :=
  if e.prior = p ∧ e.next.height = p.height+1 ∧
      e.fee.prior = p.fees ∧ e.fee.final = e.next.fees ∧
      e.fee.collected = Carry.cost e.fee.ordered + e.fee.inward + e.fee.reward + e.fee.imported ∧
      balanced bits e ∧ same bits e.fee.recovered [e.next.fees] e.fee.collected [e.prior.fees]
  then some e.next else none

theorem single (bits : Nat) (p t : Point) (e : Entry) :
    update bits p e = some t ↔ room bits e ∧ follow p e = some t := by
  have cond (q : Prop) [Decidable q] (x y : Point) :
      (if q then some x else none) = some y ↔ q ∧ x = y := by
    by_cases h : q <;> simp [h]
  simp only [update,follow,balanced,sameIff,room,List.sum_cons,List.sum_nil,Nat.add_zero,value]
  by_cases h : e.prior = p
  · subst p
    simp only [cond]
    grind
  · simp [h]

def run (bits : Nat) (p : Point) (xs : List Entry) := xs.foldlM (update bits) p

theorem allRows (bits : Nat) (p t : Point) (xs : List Entry) :
    run bits p xs = some t ↔ (∀ e ∈ xs, room bits e) ∧ walk p xs = some t := by
  induction xs generalizing p with
  | nil => simp [run,walk]
  | cons e es ih =>
    simp only [run,walk,List.foldlM_cons,List.forall_mem_cons]
    change Option.bind (update bits p e) (fun u => run bits u es) = some t ↔
      _ ∧ Option.bind (follow p e) (fun u => walk u es) = some t
    rw [Option.bind_eq_some_iff,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,a,b⟩
      obtain ⟨c,d⟩ := (single ..).mp a
      obtain ⟨f,g⟩ := (ih u).mp b
      exact ⟨⟨c,f⟩,u,d,g⟩
    · rintro ⟨⟨c,f⟩,u,d,g⟩
      exact ⟨u,(single ..).mpr ⟨c,d⟩,(ih u).mpr ⟨f,g⟩⟩

theorem agree (p t : Point) (xs : List Entry) (fits : ∀ e ∈ xs, room 120 e) :
    run 120 p xs = some t ↔ run 256 p xs = some t := by
  have wider : ∀ e ∈ xs, room 256 e := by
    intro e mem
    have h := fits e mem
    unfold room at *
    omega
  rw [allRows,allRows,and_iff_right fits,and_iff_right wider]

def compensated (e : Entry) : Entry :=
  { e with incoming := e.incoming + 1,
           fee := { e.fee with collected := e.fee.collected + 1 } }

def feesMatch (bits : Nat) (e : Entry) :=
  same bits e.fee.recovered [e.next.fees] e.fee.collected [e.prior.fees]

theorem wrongFees (bits : Nat) (p : Point) (e : Entry)
    (ok : follow p e = some e.next) :
    feesMatch bits (compensated e) = false := by
  unfold follow at ok
  rw [Bool.eq_false_iff]
  simp only [ne_eq,feesMatch,compensated,sameIff,List.sum_cons,List.sum_nil]
  split at ok
  · rename_i h
    have eq := h.1
    subst p
    omega
  contradiction

theorem refuse (bits : Nat) (p : Point) (e : Entry)
    (ok : follow p e = some e.next) :
    update bits p (compensated e) = none := by
  have h := wrongFees bits p e ok
  unfold feesMatch at h
  simp [update,h]

theorem compensate (bits : Nat) (p : Point) (e : Entry)
    (ok : follow p e = some e.next) (bound : room bits (compensated e)) :
    balanced bits (compensated e) = true := by
  simp only [room,compensated] at bound
  simp only [balanced,compensated,sameIff,List.sum_cons,List.sum_nil]
  unfold follow value at ok
  split at ok
  · rename_i h
    have eq := h.1
    subst p
    omega
  contradiction

theorem assembled {a b m w : Point} {ms : List Main} {ss : List Entry}
    {book : PairedHistory.History} (ok : assemble a b ms ss = some (book,m,w))
    (fits : ∀ e ∈ ms.map Prod.fst ++ ss, room 120 e) :
    run 120 a (ms.map Prod.fst) = some m ∧ run 256 a (ms.map Prod.fst) = some m ∧
    run 120 b ss = some w ∧ run 256 b ss = some w := by
  obtain ⟨h,k,_⟩ := checked ok
  obtain ⟨lm,ls⟩ := List.forall_mem_append.mp fits
  have x := (allRows ..).mpr ⟨lm,h⟩
  have y := (allRows ..).mpr ⟨ls,k⟩
  exact ⟨x,(agree _ _ _ lm).mp x,y,(agree _ _ _ ls).mp y⟩

namespace Sample
private def prior : Point := ⟨0,"b0","s0",12,3⟩
private def final : Point := ⟨1,"b1","s1",10,8⟩
private def row : Entry :=
  ⟨prior,final,2,3,⟨[("t",2)],3,8,6,1,0,3,1⟩,[],[]⟩

#guard sum 120 (2^120-2) [1] = some (2^120-1)
#guard (sum 120 (2^120-2) [1,1]).isNone
#guard sum 256 (2^120-2) [1,1] = some (2^120)
#guard ¬ same 120 (2^120-1) [1] (2^120-1) [1]
#guard run 120 prior [row] = some final
#guard run 256 prior [row] = some final
#guard ¬ balanced 120 { row with incoming := 3 }
#guard ¬ balanced 120 { row with outgoing := 4 }
#guard balanced 120 (compensated row)
#guard ¬ feesMatch 120 (compensated row)
#guard (update 120 prior (compensated row)).isNone
#guard (run 120 prior [row,row]).isNone
end Sample

end PairedHistory.Readback.Inclusion.ValueFlow

#print axioms PairedHistory.Readback.Inclusion.ValueFlow.total
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.sameIff
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.single
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.allRows
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.agree
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.wrongFees
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.refuse
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.compensate
#print axioms PairedHistory.Readback.Inclusion.ValueFlow.assembled
