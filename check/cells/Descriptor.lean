import Cells
namespace Cells.Descriptor
open Layered (Item wire)
open Window (ends check Bounded)
def extent (w a b : Nat) :=
  if a%8 > 4 then none else
  let tab := if a%32 < 16 then 0 else Layered.width (a/32)
  some (2 + tab + (b/2 + b%2) + (a%8)*w)

def descriptor (w : Nat) : List Nat → Option Nat
  | [a,b] => extent w a b
  | _ => none

theorem size (c : Item) (ok : Layered.valid w c) :
    descriptor w ((wire w c).take 2) = some (wire w c).length := by
  obtain ⟨x,m,tab⟩ := c
  obtain ⟨h,b,hs⟩ := ok
  have small : x.refs.length ≤ 4 := h.1.1
  have tag : x.special.toNat ≤ 1 := by cases x.special <;> decide
  have len : (2*x.payload.length-x.odd.toNat)/2 + (2*x.payload.length-x.odd.toNat)%2 =
      x.payload.length := by
    have p := h.1.2.1
    cases o : x.odd <;> simp_all <;> omega
  let a := 32*m + (if tab.isEmpty then 0 else 16) + (x.special.toNat*8+x.refs.length)
  have low : a%8 = x.refs.length := by unfold a;split <;> omega
  have stored : (if a%32 < 16 then 0 else Layered.width (a/32)) = tab.length := by
    rcases hs with empty | length
    · change tab = [] at empty
      simp [a,empty];omega
    · change tab.length = Layered.width m at length
      have ne : tab.isEmpty = false := by simp;intro e;simp [Layered.width,e] at length
      simp only [a,ne,Bool.false_eq_true,ite_false]
      split
      · omega
      rw [show (32*m+16+(x.special.toNat*8+x.refs.length))/32=m by omega,length]
  change extent w a (2*x.payload.length-x.odd.toNat) = _
  simp only [extent,low,stored,len,wire,List.length_cons,List.length_append,Frames.manyLength]
  split
  · omega
  congr 1;omega

def body (w : Nat) (cs : List Item) := cs.flatMap (wire w)
def sizes (w : Nat) (cs : List Item) := cs.map fun c => (wire w c).length

theorem bounds {w : Nat} (small : w ≤ 4) (cs : List Item)
    (ok : ∀ c ∈ cs, Layered.valid w c) : Bounded (sizes w cs) := by
  intro n hn
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp hn
  obtain ⟨h,_,st⟩ := ok c m
  have refs := Nat.mul_le_mul h.1.1 small
  have cap : Levels.count c.2.1 ≤ 3 := by
    unfold Levels.count Levels.slot
    simpa using List.length_filter_le (Levels.rises c.2.1) (List.range 3)
  have tab : c.2.2.length ≤ 136 := by
    rcases st with e|e
    · rw [e]; decide
    rw [e,Layered.width]; omega
  have pay := h.1.2.2.1
  have odd : c.1.odd.toNat ≤ 1 := by cases c.1.odd <;> decide
  simp only [wire,List.length_cons,List.length_append,Frames.manyLength]
  omega

-- Read two bytes per row. Require the whole advertised row to be present
-- before advancing the cursor, even when there is no next descriptor.
def walk (w : Nat) : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let len ← descriptor w (bs.take 2)
    guard (2 ≤ len ∧ len ≤ bs.length)
    let (ns,tail) ← walk w n (bs.drop len)
    return (len::ns,tail)

theorem recover (w : Nat) (cs : List Item) (tail : List Nat)
    (ok : ∀ c ∈ cs, Layered.valid w c) :
    walk w cs.length (body w cs ++ tail) = some (sizes w cs,tail) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have low : 2 ≤ (wire w c).length := by simp [wire]
    have fit : (wire w c).length ≤ (wire w c ++ (body w cs ++ tail)).length := by simp
    rw [show body w (c::cs) = wire w c ++ body w cs by simp [body],
      List.append_assoc,List.length_cons,walk,List.take_append_of_le_length low,
      size c (ok c (by simp))]
    simp only [Option.bind_eq_bind,Option.bind,guard,low,fit,and_self,ite_true,
      List.drop_left,ih (fun x m => ok x (by simp [m])),sizes,List.map_cons]
    rfl

theorem append {w k : Nat} {bs ns tail : List Nat}
    (h : walk w k bs = some (ns,tail)) (extra : List Nat) :
    walk w k (bs ++ extra) = some (ns,tail ++ extra) := by
  induction k generalizing bs ns with
  | zero => simp [walk] at h; simp [walk,← h.2,← h.1]
  | succ k ih =>
    rw [walk] at h
    obtain ⟨len,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
    have hit : 2 ≤ len ∧ len ≤ bs.length := by
      unfold guard at hg
      split at hg
      · assumption
      contradiction
    obtain ⟨⟨ys,z⟩,hr,h⟩ := Option.bind_eq_some_iff.mp h
    change some (len::ys,z) = some (ns,tail) at h
    cases h
    have fits : len ≤ (bs ++ extra).length := by simp; omega
    rw [walk,List.take_append_of_le_length (Nat.le_trans hit.1 hit.2),hd]
    simp only [Option.bind_eq_bind,Option.bind,guard,hit.1,fits,and_self,ite_true,
      List.drop_append_of_le_length hit.2,ih hr]
    rfl

def inspect (w k : Nat) (indexed : Bool) (bs tableIn : List Nat) := do
  let (ns,tail) ← walk w k bs
  guard tail.isEmpty
  check bs.length indexed 0 ns tableIn

theorem consumed {w k : Nat} {idx : Bool} {bs tableIn result : List Nat}
    (h : inspect w k idx bs tableIn = some result) :
    ∃ ns, walk w k bs = some (ns,[]) ∧ Bounded ns ∧ ns.sum = bs.length ∧
      result = ends 0 ns ∧ tableIn = (if idx then result else []) := by
  unfold inspect at h
  obtain ⟨⟨ns,t⟩,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
  cases t with
  | cons => simp [guard] at hg
  | nil =>
    obtain ⟨a,b,c,d⟩ := Window.required h
    exact ⟨ns,hw,a,by simpa using b,c,d⟩

theorem strict {w k : Nat} {idx : Bool} {bs tableIn result : List Nat}
    (h : inspect w k idx bs tableIn = some result) (extra : List Nat) (ne : extra ≠ [])
    (other : Bool) (table : List Nat) :
    inspect w k other (bs ++ extra) table = none := by
  obtain ⟨_,hw,_⟩ := consumed h
  simp [inspect,append hw extra,guard,ne]

theorem total (w : Nat) (cs : List Item) :
    (sizes w cs).sum = (body w cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [sizes,body] at ih ⊢

theorem exactTable {w : Nat} (small : w ≤ 4) (cs : List Item)
    (ok : ∀ c ∈ cs, Layered.valid w c) (idx : Bool) (tableIn result : List Nat) :
    inspect w cs.length idx (body w cs) tableIn = some result ↔
      result = ends 0 (sizes w cs) ∧ tableIn = (if idx then result else []) := by
  have hw := recover w cs [] ok
  rw [List.append_nil] at hw
  simp [inspect,hw,guard,Window.criterion,bounds small cs ok,total]

theorem truncated {w : Nat} (small : w ≤ 4) (cs : List Item)
    (ok : ∀ c ∈ cs, Layered.valid w c) (idx : Bool) (tableIn : List Nat)
    (n : Nat) (short : n < (body w cs).length) :
    inspect w cs.length idx ((body w cs).take n) tableIn = none := by
  cases h : inspect w cs.length idx ((body w cs).take n) tableIn with
  | none => rfl
  | some result =>
    have ne : (body w cs).drop n ≠ [] := by
      intro eq
      have len := congrArg List.length eq
      simp at len
      omega
    have bad := strict h _ ne false []
    rw [List.take_append_drop] at bad
    have yes := (exactTable small cs ok false [] (ends 0 (sizes w cs))).mpr ⟨rfl,rfl⟩
    rw [bad] at yes
    contradiction

#guard extent 4 244 255 = some 282
#guard extent 4 247 255 = none
#guard inspect 1 2 false [0,0,0,1,128] [] = some [2,5]
#guard inspect 1 2 true [0,0,0,1,128] [2,5] = some [2,5]
#guard inspect 1 2 true [0,0,0,1,128] [3,5] = none
#guard inspect 1 2 false [0,0,0,1] [] = none
#guard inspect 1 2 false [0,0,0,1,128,0] [] = none
end Cells.Descriptor
#print axioms Cells.Descriptor.size
#print axioms Cells.Descriptor.bounds
#print axioms Cells.Descriptor.recover
#print axioms Cells.Descriptor.append
#print axioms Cells.Descriptor.consumed
#print axioms Cells.Descriptor.strict
#print axioms Cells.Descriptor.total
#print axioms Cells.Descriptor.exactTable
#print axioms Cells.Descriptor.truncated
