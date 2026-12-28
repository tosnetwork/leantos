import CausalCuts

namespace PairedHistory.Readback.Inclusion.BatchEndpoints
open QueueValue (Delta State linked)
open CausalCuts (Dependencies legal)

-- Compare chain-local observations at a completed batch. This machine
-- never reads the opposite chain while applying an individual row.
def valid (bits : Nat) (s : State) (d : Delta) :=
  decide (s = (d.entry.prior,d.prior)) && QueueValue.test bits d

def nextState (d : Delta) : State := (d.entry.next,d.post)

def single (bits : Nat) : State → List Delta → Option State
  | s, [] => some s
  | s, d::ds => if valid bits s d then single bits (nextState d) ds else none

def run (bits : Nat) : List Bool → State → State → List Delta → List Delta →
    Option (State × State)
  | [], s, a, [], [] => some (s,a)
  | true::bs, s, a, d::ds, ys =>
    if valid bits s d then run bits bs (nextState d) a ds ys else none
  | false::bs, s, a, xs, d::ds =>
    if valid bits a d then run bits bs s (nextState d) xs ds else none
  | _, _, _, _, _ => none

def fits : List Bool → Nat → Nat → Bool
  | [], i, j => decide (i = 0 ∧ j = 0)
  | true::bs, i+1, j => fits bs i j
  | false::bs, i, j+1 => fits bs i j
  | _, _, _ => false

variable {bits : Nat} {s t a b : State} {xs ys : List Delta} {bs : List Bool}

theorem checked :
    single bits s xs = some t ↔ linked s xs t ∧ ∀ d ∈ xs, QueueValue.test bits d = true := by
  induction xs generalizing s with
  | nil => simp [single,linked]
  | cons d ds ih =>
    simp only [single,linked,valid,Bool.and_eq_true,decide_eq_true_eq,
      List.forall_mem_cons,nextState]
    split
    · rename_i h; simp [ih,h.1,h.2]
    · rename_i h; simp; grind

theorem product (ok : fits bs xs.length ys.length = true) :
    run bits bs s a xs ys = some (t,b) ↔
      single bits s xs = some t ∧ single bits a ys = some b := by
  induction bs generalizing xs ys s a with
  | nil => cases xs <;> cases ys <;> simp_all [fits,run,single]
  | cons x bs ih =>
    cases x with
    | true =>
      cases xs with
      | nil => simp [fits] at ok
      | cons d ds =>
        simp only [List.length_cons,fits] at ok
        rw [run,single]
        split
        · exact ih ok
        simp
    | false =>
      cases ys with
      | nil => simp [fits] at ok
      | cons d ds =>
        simp only [List.length_cons,fits] at ok
        rw [run,single]
        split
        · exact ih ok
        simp

theorem legalFits {d : Dependencies} {i j n m : Nat}
    (ok : legal d bs i j = true)
    (left : d.forward.length = i+n) (right : d.reverse.length = j+m) :
    fits bs n m = true := by
  induction bs generalizing i j n m with
  | nil => simp [legal] at ok; have : n = 0 := by omega
           have : m = 0 := by omega
           simp_all [fits]
  | cons x bs ih =>
    cases x <;> simp only [legal,Bool.and_eq_true,CausalCuts.readyIff] at ok
    · obtain ⟨⟨r,h,_⟩,tail⟩ := ok
      have lt := List.getElem?_eq_some_iff.mp h
      cases m with
      | zero => obtain ⟨_,_⟩ := lt; omega
      | succ m => exact ih tail left (by omega)
    · obtain ⟨⟨r,h,_⟩,tail⟩ := ok
      have lt := List.getElem?_eq_some_iff.mp h
      cases n with
      | zero => obtain ⟨_,_⟩ := lt; omega
      | succ n => exact ih tail (by omega) right

theorem reorder {d : Dependencies} {order : List Bool}
    (raw : fits bs xs.length ys.length = true)
    (ok : legal d order 0 0 = true)
    (left : d.forward.length = xs.length) (right : d.reverse.length = ys.length) :
    run bits bs s a xs ys = run bits order s a xs ys := by
  have h : fits order xs.length ys.length = true :=
    legalFits ok (by simpa using left) (by simpa using right)
  apply Option.ext
  intro p
  obtain ⟨t,b⟩ := p
  exact (product raw).trans (product h).symm

-- Bind the rows to the same declarations used by the causal scanner.
theorem paired {base old : Tip} {masters shards : List ArchiveTips.Ref}
    {ms : List ArchiveTips.Declaration} {ss : List PairedCuts.Shard}
    {pending : List Entry} {order : List Bool}
    (raw : fits bs xs.length ys.length = true)
    (ok : CausalCuts.scan base old masters shards ms ss order = some pending)
    (left : xs.map Delta.entry = ms.map (fun m => m.1.1))
    (right : ys.map Delta.entry = ss.map Prod.fst) :
    run bits bs s a xs ys = run bits order s a xs ys := by
  unfold CausalCuts.scan at ok
  split at ok
  · rename_i h
    apply reorder raw h
    · simpa [CausalCuts.deps] using congrArg List.length left.symm
    · simpa [CausalCuts.deps] using congrArg List.length right.symm
  contradiction

private def p : Point := ⟨0,"a","x",0,0⟩
private def q : Point := ⟨1,"b","y",0,0⟩
private def row : Entry := ⟨p,q,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def d : Delta := ⟨row,[],[],[],[],[],[],[],0⟩
private def trial (steps : List Bool) :=
  run 120 steps (p,[]) (p,[]) [d] [d]
#guard trial [true,false] == some ((q,[]),(q,[]))
#guard trial [true,false] == trial [false,true]
#guard (trial [true,true]).isNone
#guard (trial [true]).isNone
#guard (trial [false,true,true]).isNone
#guard (run 120 [true,false] (q,[]) (p,[]) [d] [d]).isNone

#print axioms paired
#print axioms checked
#print axioms product
#print axioms legalFits
#print axioms reorder
end PairedHistory.Readback.Inclusion.BatchEndpoints
