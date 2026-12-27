import Owner
namespace Reshare
open Steps Chain Accumulate Shared Owner

def share (s : State) (n : Nat) : State :=
  {s with others := s.others ++ List.replicate n s.owner,
          refs := fun p => s.refs p + if p = s.owner then n else 0}

theorem exactCount (s : State) (n : Nat) (ok : accurate s) :
    accurate (share s n) := by
  intro p
  by_cases h : p = s.owner
  · subst p
    simp [share,ok s.owner]
    omega
  · simp [share,h,Ne.symm h,List.count_replicate,ok p]

def history (s : State) := s.others.map s.heap

theorem retain (s : State) (n k : Nat) (e : Entry) (v : View)
    (ok : accurate s) (free : (share s n).refs k = 0) :
    let u := commit (share s n) k e v
    accurate u ∧ unique u ∧ current u = canonical (posted (current s) v) ∧
    history u = history s ++ List.replicate n (current s) := by
  obtain ⟨a,b,_,h⟩ := preserve (share s n) k e v (exactCount s n ok) free
  refine ⟨a,b,result _ _ _ _,?_⟩
  unfold history
  rw [h]
  simp [share,current]

inductive Trace : State → List (Nat × Event) → State → Int → Prop
| done (s : State) : Trace s [] s 0
| step (s : State) (n k : Nat) (p : Event) (v : View) (ps : List (Nat × Event)) (u : State) (z : Int)
    (free : (share s n).refs k = 0) (hv : execute p = some v)
    (rest : Trace (commit (share s n) k p.e v) ps u z) :
    Trace s ((n,p)::ps) u ((load v.mem (p.e.base+24) 8 : Int) + z)

theorem liftBatch (s : State) (ok : accurate s) (ps : List (Nat × Event)) (ys : List Int) (z : Int)
    (success : batch (current s) (ps.map Prod.snd) = some (ys,z)) :
    ∃ u tail, Trace s ps u z ∧ accurate u ∧ current u = ys ∧
      history u = history s ++ tail ∧ tail.length = (ps.map Prod.fst).sum := by
  induction ps generalizing s z with
  | nil =>
    simp [batch] at success
    exact ⟨s,[],by rw [← success.2]; exact .done _,ok,success.1,by simp,by simp⟩
  | cons head ps ih =>
    obtain ⟨n,p⟩ := head
    obtain ⟨k,free⟩ := vacant (share s n) (exactCount s n ok)
    cases hv : execute p with
    | none => simp [batch,hv] at success
    | some v =>
      obtain ⟨a,_,c,h⟩ := retain s n k p.e v ok free
      cases hb : batch (canonical (posted (current s) v)) (ps.map Prod.snd) with
      | none => simp [batch,hv,hb] at success
      | some pair =>
        obtain ⟨y,q⟩ := pair
        simp [batch,hv,hb] at success
        obtain ⟨rfl,rfl⟩ := success
        rw [← c] at hb
        obtain ⟨u,tail,t,a',h',e,l⟩ := ih _ a _ hb
        exact ⟨u, List.replicate n (current s) ++ tail,
          .step _ _ _ _ _ _ _ _ free hv t, a',h',by rw [e,h,List.append_assoc],by simp [l]⟩

end Reshare
#print axioms Reshare.exactCount
#print axioms Reshare.retain
#print axioms Reshare.liftBatch

-- A full share of 2^56 makes a seven-byte read observably wrong.
namespace Reshare.Example
open Steps Chain Shared Owner

private def input (arm : Bool) : Event :=
  let m := fun i => if i = 31 ∨ i = 94 then 1 else 0
  ⟨⟨m,0,64,4096⟩,arm,99,98,97,96,95⟩

private def initial : State := ⟨0,[],fun _ => [5],fun i => if i = 0 then 1 else 0⟩

private def pair (arm : Bool) := do
  let p := input arm
  let v ← execute p
  let s := commit (share initial 2) 1 p.e v
  let t := commit (share s 1) 2 p.e v
  return (history t, Accumulate.value (current t), t.refs 0, t.refs 1, t.refs 2)

#guard canonical [0,0,0] = [0]
#guard canonical [-1,1,0] = [-1,1]
#guard batch [5] [input false,input true] = some ([5,32],0)
#guard pair false = some ([[5],[5],[5,16]],144115188075855877,2,1,1)
#guard pair true = pair false
end Reshare.Example
