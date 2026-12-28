import BatchEndpoints

namespace PairedHistory.Readback.Inclusion.ResumePosition
open QueueValue (State Delta)
open BatchEndpoints

variable {bits : Nat} {s t a b : State} {xs ys left right : List Delta}

theorem height (ok : single bits s xs = some t) :
    t.1.height = s.1.height + xs.length := by
  induction xs generalizing s with
  | nil => have h : s = t := Option.some.inj ok; simp [h]
  | cons d ds ih =>
    rw [single] at ok
    split at ok
    · rename_i h
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨rfl,test⟩ := h
      simp only [QueueValue.test,Bool.and_eq_true,decide_eq_true_eq] at test
      obtain ⟨_,_,_,_,_,_,_,_,_,step,_,_⟩ := test
      have tail := ih ok
      simp only [List.length_cons,nextState] at *
      omega
    contradiction

theorem append (bits : Nat) (s : State) (xs ys : List Delta) :
    single bits s (xs ++ ys) =
      (single bits s xs).bind (fun t => single bits t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append,single]
    split
    · exact ih _
    rfl

-- Use the local applied state, including its ordered queue. A published
-- client cursor alone does not identify the applied shard prefix.
def locate (bits : Nat) (s t : State) (rows : List Delta) : Option (List Delta) :=
  let n := t.1.height - s.1.height
  if single bits s (rows.take n) = some t then some (rows.drop n) else none

theorem found :
    locate bits s t xs = some left ↔
      ∃ front, xs = front ++ left ∧ single bits s front = some t := by
  constructor
  · unfold locate
    dsimp only
    split
    · rename_i h
      intro eq
      cases eq
      exact ⟨_,List.take_append_drop .. |>.symm,h⟩
    simp
  · rintro ⟨front,rfl,ok⟩
    have n : t.1.height - s.1.height = front.length := by have := height ok; omega
    simp [locate,n,ok]

theorem resume (ok : locate bits s t xs = some left) :
    single bits t left = single bits s xs := by
  obtain ⟨front,rfl,h⟩ := found.mp ok
  rw [append,h]
  rfl

theorem paired {order continuation : List Bool}
    (first : locate bits s t xs = some left)
    (second : locate bits a b ys = some right)
    (full : fits order xs.length ys.length = true)
    (remaining : fits continuation left.length right.length = true) :
    run bits continuation t b left right = run bits order s a xs ys := by
  apply Option.ext
  rintro ⟨u,v⟩
  rw [product remaining,product full,resume first,resume second]

private def p : Point := ⟨8,"a","x",0,0⟩
private def q : Point := ⟨9,"b","y",0,0⟩
private def row : Entry := ⟨p,q,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def d : Delta := ⟨row,[],[],[],[],[],[],[],0⟩
private def restored (t : State) := locate 120 (p,[]) t [d]
#guard (restored (p,[])).map List.length == some 1
#guard (restored (q,[])).map List.length == some 0
#guard (restored ({q with height := 10},[])).isNone
#guard (restored ({q with height := 7},[])).isNone
#guard (restored ({q with block := "other"},[])).isNone
#guard (restored (q,[⟨"m","e",0,0,0⟩])).isNone

#print axioms height
#print axioms append
#print axioms found
#print axioms resume
#print axioms paired
end PairedHistory.Readback.Inclusion.ResumePosition
