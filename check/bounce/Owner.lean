import Shared
import Chain
namespace Owner
open Chain Shared Accumulate Steps

def current (s : State) := s.heap s.owner

def commit (s : State) (fresh : Nat) (e : Entry) (v : View) : State :=
 let r : Bounce.Result := ⟨load v.mem (e.base+24) 8, load v.mem v.src 8, v.src,v.dst⟩
 let w := write s fresh r
 {w with heap := fun p => if p = w.owner then canonical (current w) else w.heap p}

theorem result (s : State) (fresh : Nat) (e : Entry) (v : View) :
 current (commit s fresh e v) = canonical (posted (current s) v) := by
 simp [current,commit,write,collect,posted]

theorem preserve (s : State) (fresh : Nat) (e : Entry) (v : View)
 (ha : accurate s) (hf : s.refs fresh = 0) :
 let u := commit s fresh e v
 accurate u ∧ unique u ∧ u.others = s.others ∧ u.others.map u.heap = s.others.map s.heap := by
 let r : Bounce.Result := ⟨load v.mem (e.base+24) 8, load v.mem v.src 8, v.src,v.dst⟩
 let w := write s fresh r
 have hw : accurate w := counts s fresh r ha hf
 have hu : unique w := exclusive s fresh r
 have hn : w.owner ∉ w.others := fun h => (sharedIff w hw).mpr h hu
 refine ⟨hw,hu,rfl,?_⟩
 apply Eq.trans _ (aliases s fresh r ha hf).2
 apply List.map_congr_left
 intro p hm
 have ne : p ≠ w.owner := by
   intro h
   exact hn (h ▸ hm)
 exact if_neg' ne
where
 if_neg' {p : Nat} (h : p ≠ (write s fresh ⟨load v.mem (e.base+24) 8,load v.mem v.src 8,v.src,v.dst⟩).owner) :
   (commit s fresh e v).heap p =
   (write s fresh ⟨load v.mem (e.base+24) 8,load v.mem v.src 8,v.src,v.dst⟩).heap p := by
   simp only [commit, h, ↓reduceIte]

theorem vacant (s : State) (ha : accurate s) : ∃ i, s.refs i = 0 := by
 let l := s.owner :: s.others
 let i := l.sum + 1
 have bound (xs : List Nat) (k : Nat) (h : k ∈ xs) : k ≤ xs.sum := by
   induction xs with
   | nil => simp at h
   | cons x xs ih =>
     rw [List.sum_cons]
     rcases List.mem_cons.mp h with he|ht
     · omega
     have := ih ht
     omega
 have hn : i ∉ l := fun h => (Nat.lt_irrefl l.sum) (bound l i h)
 exact ⟨i,(ha i).trans (List.count_eq_zero_of_not_mem hn)⟩

inductive Follows : State → List Event → State → Int → Prop where
 | stop (s : State) : Follows s [] s 0
 | more {s u : State} {p : Event} {ps : List Event} {v : View} {fresh : Nat} {z : Int}
   (hv : execute p = some v) (hf : s.refs fresh = 0)
   (tail : Follows (commit s fresh p.e v) ps u z) :
   Follows s (p::ps) u ((load v.mem (p.e.base+24) 8 : Int)+z)

theorem lift (s : State) (ha : accurate s) (ps : List Event) (ys : List Int) (z : Int)
 (h : batch (current s) ps = some (ys,z)) :
 ∃ u, Follows s ps u z ∧ accurate u ∧ current u = ys ∧
 u.others = s.others ∧ u.others.map u.heap = s.others.map s.heap := by
 induction ps generalizing s z with
 | nil =>
   simp [batch] at h
   exact ⟨s,by rw [← h.2]; exact .stop s,ha,h.1,rfl,rfl⟩
 | cons p ps ih =>
   cases he : execute p with
   | none => simp [batch,he] at h
   | some v =>
     obtain ⟨i,hi⟩ := vacant s ha
     obtain ⟨hc,_,ho,hm⟩ := preserve s i p.e v ha hi
     cases hb : batch (canonical (posted (current s) v)) ps with
     | none => simp [batch,he,hb] at h
     | some q =>
       obtain ⟨xs,w⟩ := q
       simp [batch,he,hb] at h
       obtain ⟨rfl,rfl⟩ := h
       rw [← result s i p.e v] at hb
       obtain ⟨u,ht,hu,hy,heq,hmap⟩ := ih _ hc w hb
       exact ⟨u,.more he hi ht,hu,hy,heq.trans ho,hmap.trans hm⟩

theorem sequence (s : State) (ha : accurate s) (ps : List Event)
 (hp : ∀ p ∈ ps, good p) (hx : valid (current s)) (hw : (current s).length ≤ 3)
 (lo : 0 ≤ value (current s)) (hi : value (current s) + fees ps < Limit) :
 ∃ u z, Follows s ps u z ∧ accurate u ∧ valid (current u) ∧ (current u).length ≤ 3 ∧
 u.others = s.others ∧ u.others.map u.heap = s.others.map s.heap ∧
 value (current u) = value (current s) + fees ps ∧
 value (current u) + z = value (current s) + funds ps := by
 obtain ⟨ys,z,hb,hy,hw',he,ht⟩ := path ps hp (current s) hx hw lo hi
 obtain ⟨u,hu,hc,rfl,ho,hm⟩ := lift s ha ps ys z hb
 exact ⟨u,z,hu,hc,hy,hw',ho,hm,he,ht⟩
end Owner
#print axioms Owner.result
#print axioms Owner.preserve
#print axioms Owner.vacant
#print axioms Owner.lift
#print axioms Owner.sequence
