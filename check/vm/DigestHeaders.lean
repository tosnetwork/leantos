import Machine

namespace DigestHeaders

-- Classify the ten-bit HASHEXT selector for two byte-aligned slices.
-- The dynamic ID is supplied separately. Appending assumes an initially
-- empty builder. The result records layout, status, gas and ticks only.

def ext (i : Nat) := [249,4+i/256,i%256]

def readExt : List Nat → Option (Nat × List Nat)
  | 249::a::b::xs => if 4 ≤ a ∧ a < 8 ∧ b < 256 then some ((a-4)*256+b,xs) else none
  | _ => none

theorem direct (i : Nat) (h : i < 1024) (xs : List Nat) :
    readExt (ext i ++ xs) = some (i,xs) := by
  simp [ext,readExt,show 4+i/256 < 8 by omega,Nat.le_add_right,Nat.mod_lt _ (by decide : 0<256)]
  omega

theorem full (l : List Nat) (g f : Nat) (h : f+l.sum ≤ g) :
    Machine.Page.charge g f l = f+l.sum := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at *
    rw [Machine.Page.charge,ite_eq_right (by omega),ih _ (by omega)]
    omega

theorem partialCost (l : List Nat) (g f : Nat) (h : g < f+l.sum) :
    g < Machine.Page.charge g f l := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih =>
    rw [List.sum_cons] at h
    rw [Machine.Page.charge]
    split
    · assumption
    · exact ih _ (by omega)

def key (i d : Nat) := if i%256 = 255 then d else i%256

def usable (i : Nat) := i%256 < 5 ∨ i%256 = 255

def rev (i : Nat) := i/256%2

def add (i : Nat) := i/512

def ratio (j : Nat) := [33,16,19,11,6][j]?.getD 1

def size (j : Nat) := if j = 0 ∨ j = 3 then 32 else 64

def lead (i d : Nat) :=
  if add i = 1 then [200,3] ++ (if i%256=255 then [129,0,d] else []) else []

def setup (i : Nat) :=
  if add i = 1 then [18,18] ++ (if i%256=255 then [34] else []) else []

def bytes (i d : Nat) := lead i d ++ ext i

def first (i a b : Nat) := if rev i = 1 then b else a

def fee (j n t : Nat) := n + t / ratio j

def segments (i d a b : Nat) :=
  let j := key i d
  let p := fee j 1 (first i a b)
  if j < 5 then [p,fee j 2 (a+b)-p] else []

def charges (i d a b : Nat) := setup i ++ [34] ++ segments i d a b

def due (i d a b : Nat) := (charges i d a b).sum

def typeTag (i d : Nat) := if add i=1 then 3 else if size (key i d)=32 then 1 else 2

def position (i u : Nat) :=
  if add i=1 ∧ u ≤ 36 then u/18+1 else
  if add i=1 ∧ i%256=255 ∧ u ≤ 70 then 4 else (setup i).length+2

structure Result where
  status : Int
  used : Nat
  ticks : Nat
  layout : Nat

def run (i d a b g : Nat) : Result :=
  let c := Machine.Page.charge g 0 (charges i d a b)
  let n := (setup i).length + 2
  if g < c then ⟨-14,c,position i c,0⟩
  else if key i d < 5 then
    if g < c+5 then ⟨-14,c+5,n+1,0⟩ else ⟨0,c+5,n,typeTag i d⟩
  else if g < c+50 then ⟨-14,c+50,n+1,0⟩ else ⟨5,c+50,n,0⟩

theorem raw (i d : Nat) (h : i < 1024) (tail : List Nat) :
    readExt ((bytes i d ++ tail).drop (lead i d).length) = some (i,tail) := by
  simp [bytes,List.append_assoc,direct _ h]

theorem flags (i : Nat) (h : i < 1024) :
    add i < 2 ∧ rev i < 2 ∧ add i*512+rev i*256+i%256=i := by
  unfold add rev
  omega

theorem available (i : Nat) : usable i ↔ ∃ d < 255, key i d < 5 := by
  unfold usable key
  constructor
  · intro h
    exact ⟨0,by decide,by split <;> omega⟩
  · rintro ⟨d,_,k⟩
    split at k <;> omega

def through (i d : Nat) (before after : Bool) := before && decide (key i d < 5) && after

theorem noSuccess (i d : Nat) (h : ¬usable i) (before after : Bool) :
    through i d before after = false := by
  have ge : ¬key i d < 5 := by unfold key;unfold usable at h;split <;> omega
  simp [through,ge]

theorem fixed (i d : Nat) (h : i%256 ≠ 255) : key i d = i%256 := by simp [key,h]

theorem dynamicId (i d : Nat) (h : i%256 = 255) : key i d = d := by simp [key,h]

theorem total (i d a b : Nat) (h : key i d < 5) :
    due i d a b = (setup i).sum + 34 + fee (key i d) 2 (a+b) := by
  have le : first i a b ≤ a+b := by unfold first;split <;> omega
  have mono := Nat.div_le_div_right (c := ratio (key i d)) le
  simp [due,charges,segments,h,fee]
  omega

theorem noBody (i d a b : Nat) (h : ¬key i d < 5) :
    due i d a b = (setup i).sum + 34 := by simp [due,charges,segments,h]

theorem funded (i d a b g : Nat) (h : due i d a b ≤ g) :
    Machine.Page.charge g 0 (charges i d a b) = due i d a b := by
  simpa [due] using full (charges i d a b) g 0 (by simpa [due] using h)

theorem low (i d a b g : Nat) (h : g < due i d a b) :
    (run i d a b g).status = -14 := by
  have e := partialCost (charges i d a b) g 0 (by simpa [due] using h)
  simp [run,e]

theorem ok (i d a b g : Nat) (k : key i d < 5) (h : due i d a b+5 ≤ g) :
    run i d a b g = ⟨0,due i d a b+5,(setup i).length+2,typeTag i d⟩ := by
  simp [run,funded i d a b g (by omega),show ¬ g < due i d a b by omega,k,Nat.not_lt.mpr h]

theorem rejected (i d a b g : Nat) (k : ¬key i d < 5) (h : due i d a b+50 ≤ g) :
    run i d a b g = ⟨5,due i d a b+50,(setup i).length+2,0⟩ := by
  simp [run,funded i d a b g (by omega),show ¬ g < due i d a b by omega,k,Nat.not_lt.mpr h]

theorem iffSuccess (i d a b g : Nat) :
    (run i d a b g).status = 0 ↔ key i d < 5 ∧ due i d a b+5 ≤ g := by
  by_cases u : g < due i d a b
  · rw [low _ _ _ _ _ u];omega
  unfold run
  rw [funded _ _ _ _ _ (by omega)]
  simp only
  (repeat' split) <;> simp <;> omega

theorem reachable (i a b : Nat) :
    usable i ↔ ∃ d < 255, ∃ g, (run i d a b g).status = 0 := by
  rw [available]
  constructor
  · rintro ⟨d,v,k⟩
    exact ⟨d,v,due i d a b+5,(iffSuccess _ _ _ _ _).mpr ⟨k,Nat.le_refl _⟩⟩
  · rintro ⟨d,v,g,h⟩
    exact ⟨d,v,((iffSuccess _ _ _ _ _).mp h).1⟩

theorem unavailable (i : Nat) (h : ¬usable i) (d a b g : Nat) :
    (run i d a b g).status ≠ 0 := by
  rw [Ne,iffSuccess]
  unfold usable at h
  unfold key
  split <;> omega

theorem budgetCap (i : Nat) : (setup i).sum ≤ 70 := by
  unfold setup
  (repeat' split) <;> decide

theorem witness (i a b : Nat) (ha : a ≤ 127) (hb : b ≤ 127) :
    (run i 0 a b 800).status = 0 ↔ usable i := by
  rw [iffSuccess]
  have pred : key i 0 < 5 ↔ usable i := by unfold key usable;split <;> omega
  constructor
  · exact fun h => pred.mp h.1
  · intro h
    refine ⟨pred.mpr h,?_⟩
    rw [total _ _ _ _ (pred.mpr h)]
    have u := budgetCap i
    have z := Nat.div_le_self (a+b) (ratio (key i 0))
    unfold fee
    omega

theorem completeRefusal (i d a b : Nat) (h : ¬key i d < 5) :
    run i d a b 800 = ⟨5,(setup i).sum+84,(setup i).length+2,0⟩ := by
  have p := noBody i d a b h
  have bnd := budgetCap i
  rw [rejected _ _ _ _ _ h (by omega),p]

#guard (run 0 0 0 0 41).status == 0
#guard (run 5 0 0 0 84).status == 5

end DigestHeaders

#print axioms DigestHeaders.direct
#print axioms DigestHeaders.full
#print axioms DigestHeaders.partialCost
#print axioms DigestHeaders.raw
#print axioms DigestHeaders.flags
#print axioms DigestHeaders.available
#print axioms DigestHeaders.noSuccess
#print axioms DigestHeaders.fixed
#print axioms DigestHeaders.dynamicId
#print axioms DigestHeaders.total
#print axioms DigestHeaders.noBody
#print axioms DigestHeaders.funded
#print axioms DigestHeaders.low
#print axioms DigestHeaders.ok
#print axioms DigestHeaders.rejected
#print axioms DigestHeaders.iffSuccess
#print axioms DigestHeaders.reachable
#print axioms DigestHeaders.unavailable
#print axioms DigestHeaders.budgetCap
#print axioms DigestHeaders.witness
#print axioms DigestHeaders.completeRefusal
