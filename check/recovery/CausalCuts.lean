import PairedCuts

namespace PairedHistory.Readback.Inclusion.CausalCuts
open ArchiveTips (Ref Declaration reference)
open PairedCuts (Shard)

-- Archive index zero is the anchor. After i advances the available
-- prefix ends at index i, independently of the anchor's block height.
structure Dependencies where
  masters : List Ref
  shards : List Ref
  forward : List Ref
  reverse : List Ref

def ready (needs available : List Ref) (i j : Nat) :=
  needs[i]?.any (fun r => (available.take (j+1)).contains r)

theorem readyIff (needs available : List Ref) (i j : Nat) :
    ready needs available i j = true ↔
      ∃ r, needs[i]? = some r ∧ r ∈ available.take (j+1) := by
  cases h : needs[i]? <;> simp [ready,h]

-- true advances the master, false advances the shard.
def legal (d : Dependencies) : List Bool → Nat → Nat → Bool
  | [], i, j => decide (d.forward.length = i ∧ d.reverse.length = j)
  | true :: xs, i, j => ready d.forward d.shards i j && legal d xs (i+1) j
  | false :: xs, i, j => ready d.reverse d.masters j i && legal d xs i (j+1)

inductive Interleaving (d : Dependencies) : Nat → Nat → Prop
| done : Interleaving d d.forward.length d.reverse.length
| left {i j r} : d.forward[i]? = some r → r ∈ d.shards.take (j+1) →
    Interleaving d (i+1) j → Interleaving d i j
| right {i j r} : d.reverse[j]? = some r → r ∈ d.masters.take (i+1) →
    Interleaving d i (j+1) → Interleaving d i j

theorem witness (d : Dependencies) (i j : Nat) :
    Interleaving d i j ↔ ∃ xs, legal d xs i j = true := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨[],by simp [legal]⟩
    | left a b _ ih =>
      obtain ⟨xs,h⟩ := ih
      exact ⟨true::xs,by simp only [legal,Bool.and_eq_true,readyIff]; exact ⟨⟨_,a,b⟩,h⟩⟩
    | right a b _ ih =>
      obtain ⟨xs,h⟩ := ih
      exact ⟨false::xs,by simp only [legal,Bool.and_eq_true,readyIff]; exact ⟨⟨_,a,b⟩,h⟩⟩
  · rintro ⟨xs,h⟩
    induction xs generalizing i j with
    | nil =>
      simp [legal] at h
      rw [← h.1,← h.2]
      exact .done
    | cons x xs ih =>
      cases x <;> simp only [legal,Bool.and_eq_true,readyIff] at h
      · obtain ⟨⟨_,a,b⟩,t⟩ := h
        exact .right a b (ih _ _ t)
      · obtain ⟨⟨_,a,b⟩,t⟩ := h
        exact .left a b (ih _ _ t)

theorem blocked {d : Dependencies} {i j : Nat}
    (more : i < d.forward.length ∨ j < d.reverse.length)
    (left : ready d.forward d.shards i j = false)
    (right : ready d.reverse d.masters j i = false) : ¬ Interleaving d i j := by
  rw [witness]
  rintro ⟨xs,h⟩
  cases xs with
  | nil => simp [legal] at h; omega
  | cons x xs => cases x <;> simp [legal,left,right] at h

def deps (masters shards : List Ref) (ms : List Declaration) (ss : List Shard) :
    Dependencies := ⟨masters,shards,ms.map reference,ss.map Prod.snd⟩

def scan (base old : Tip) (masters shards : List Ref)
    (ms : List Declaration) (ss : List Shard) (steps : List Bool) :=
  if legal (deps masters shards ms ss) steps 0 0 then
    PairedCuts.scan base old masters shards ms ss
  else none

theorem accepted {base old : Tip} {masters shards : List Ref}
    {ms : List Declaration} {ss : List Shard} {pending : List Entry} :
    (∃ steps, scan base old masters shards ms ss steps = some pending) ↔
      Interleaving (deps masters shards ms ss) 0 0 ∧
      PairedCuts.scan base old masters shards ms ss = some pending := by
  rw [witness]
  constructor
  · rintro ⟨steps,h⟩
    unfold scan at h
    split at h
    · exact ⟨⟨steps,by assumption⟩,h⟩
    contradiction
  · rintro ⟨⟨steps,h⟩,ok⟩
    exact ⟨steps,by simp [scan,h,ok]⟩

private def a : Ref := ((10,"ma"),"a")
private def b : Ref := ((11,"mb"),"b")
private def x : Ref := ((30,"sx"),"x")
private def y : Ref := ((31,"sy"),"y")
private def cycle : Dependencies := ⟨[a,b],[x,y],[y],[b]⟩
#guard !legal cycle [true,false] 0 0
#guard !legal cycle [false,true] 0 0
#guard legal {cycle with forward := [x]} [true,false] 0 0
#guard legal {cycle with reverse := [a]} [false,true] 0 0
#guard !legal {cycle with reverse := [a]} [false] 0 0
#guard !legal {cycle with reverse := [a]} [false,true,true] 0 0
#guard !legal {cycle with reverse := [(a.1,"other")]} [false,true] 0 0

#print axioms readyIff
#print axioms witness
#print axioms blocked
#print axioms accepted
end PairedHistory.Readback.Inclusion.CausalCuts
