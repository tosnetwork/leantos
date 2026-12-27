import ResumeStream

namespace Cells.SharedGraph.Multiple.CheckedStream.Buffer
open Inverse (Bytes)
open CheckedFrame
open Reencode (Packet)

abbrev Frames := List (List Nat)
def wire (frames : Frames) := frames.flatMap wrap

def Valid (cap : Nat) (frames : Frames) : Prop :=
  ∀ f ∈ frames, PacketList.legal f ∧ (wrap f).length ≤ cap

variable {cap k : Nat} {frames chunks : Frames} {bs t : List Nat} {ps : List Packet}

theorem bytes (h : Valid cap frames) : Bytes (wire frames) := by
  induction frames with
  | nil => simp [wire,Inverse.Bytes]
  | cons f fs ih =>
    exact StreamCut.appendBytes (wireSize (h f (by simp)).1).1
      (ih (fun x m => h x (by simp [m])))

theorem partialTail (h : Valid cap frames) (prefixOk : bs <+: wire frames)
    (e : drain k bs = (ps,t)) (remaining : ps.length < k) :
    t = [] ∨ ∃ f ∈ frames, t <+: wrap f ∧ t.length < (wrap f).length := by
  induction frames generalizing bs ps k with
  | nil =>
    have empty : bs = [] := by simpa [wire] using prefixOk
    subst bs
    cases k with
    | zero => omega
    | succ k => exact Or.inl (congrArg Prod.snd e).symm
  | cons f fs ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hf := (h f (by simp)).1
      have rest : Valid cap fs := fun x m => h x (by simp [m])
      change bs <+: wrap f ++ wire fs at prefixOk
      by_cases small : bs.length < (wrap f).length
      · have cut : bs = (wrap f).take bs.length := by
          obtain ⟨u,eq⟩ := prefixOk
          have z := congrArg (List.take bs.length) eq
          rwa [List.take_left,List.take_append_of_le_length (by omega)] at z
        have fail : readChecked bs = none := by
          rw [cut]
          exact strictCut hf _ small
        simp [drain,fail] at e
        obtain ⟨rfl,rfl⟩ := e
        exact Or.inr ⟨f,by simp,cut.symm ▸ List.take_prefix bs.length (wrap f),small⟩
      · let r := bs.drop (wrap f).length
        have q : bs = wrap f ++ r := by
          obtain ⟨u,eq⟩ := prefixOk
          have z := congrArg (List.take (wrap f).length) eq
          rw [List.take_append_of_le_length (by omega),List.take_left] at z
          exact (List.take_append_drop _ bs).symm.trans (by rw [z])
        have rp : r <+: wire fs := by
          obtain ⟨u,eq⟩ := prefixOk
          rw [q,List.append_assoc] at eq
          exact ⟨u,List.append_cancel_left eq⟩
        have br : Bytes r := by
          obtain ⟨u,eq⟩ := rp
          have data := bytes rest
          rw [←eq] at data
          exact fun i m => data i (List.mem_append_left _ m)
        obtain ⟨p,parsed,_⟩ := Reencode.roundtrip hf
        cases a : drain k r with
        | mk qs v =>
          simp only [q,drain,accept hf br parsed,a] at e
          cases e
          rcases ih rest rp a (by simpa using remaining) with empty|⟨g,m,z,d⟩
          · exact Or.inl empty
          · exact Or.inr ⟨g,by simp [m],z,d⟩

theorem prefixBytes (h : Valid cap frames) (pre : bs <+: wire frames) : Bytes bs := by
  obtain ⟨u,eq⟩ := pre
  have data := bytes h
  rw [←eq] at data
  exact fun i m => data i (List.mem_append_left _ m)

theorem liveBound (h : Valid cap frames) (pre : chunks.flatten <+: wire frames)
    (e : gather k [] chunks = (ps,t)) (remaining : ps.length < k) :
    t.length ≤ cap - 1 := by
  rw [fragments k (prefixBytes h pre)] at e
  rcases partialTail h pre e remaining with rfl|⟨f,m,_,lt⟩
  · simp
  · have := (h f m).2
    omega

-- The caller takes ownership of all remaining bytes when the quota is met.
def splitTail (budget : Nat) (ps : List Packet) (t : List Nat) :=
  if ps.length < budget then (t,[]) else ([],t)

theorem handoff (h : Valid cap frames) (pre : chunks.flatten <+: wire frames)
    (e : gather k [] chunks = (ps,t)) :
    let r := splitTail k ps t
    r.1.length ≤ cap - 1 ∧ r.1 ++ r.2 = t ∧
      (enc ps).length + r.1.length + r.2.length = chunks.flatten.length ∧
      (ps.length = k → r.1 = [] ∧ r.2 = t) := by
  have size := (limits (prefixBytes h pre) e).2.1
  by_cases lt : ps.length < k
  · simp [splitTail,lt,size,liveBound h pre e lt,Nat.ne_of_lt lt]
  · simp [splitTail,lt,size]

theorem inputBound {left right : Frames} {chunk : List Nat}
    (h : Valid cap frames) (pre : (left ++ chunk::right).flatten <+: wire frames)
    (e : gather k [] left = (ps,t)) (remaining : ps.length < k) :
    (t ++ chunk).length ≤ (cap - 1) + chunk.length := by
  rw [List.flatten_append] at pre
  have ready : left.flatten <+: wire frames :=
    List.IsPrefix.trans (List.prefix_append _ _) pre
  rw [List.length_append]
  exact Nat.add_le_add_right (liveBound h ready e remaining) _

theorem noBound (n : Nat) :
    ∃ s, Bytes s ∧ n < s.length ∧ gather 1 [] [s] = ([],s) := by
  let z := 0 :: List.replicate n 0
  have clean : Bytes z := by simp [z,Bytes]
  have reject : readChecked z = none := by
    cases ok : readChecked z with
    | none => rfl
    | some v =>
      obtain ⟨u,h,_,eq⟩ := (exactWire clean).mp ok
      obtain ⟨f,xs,rfl,_,_⟩ := header h
      simp [z,wrap,mark] at eq
  exact ⟨z,clean,by simp [z],by simp [gather,drain,reject]⟩

theorem atLimit {u : List Nat} (law : PacketList.legal u) :
    ∀ n : Nat, ∃ fs ps t, Valid (wrap u).length fs ∧
      gather 1 [] [wire fs] = (ps,t) ∧ ps.length = 1 ∧ n < t.length := by
  intro n
  let copies := List.replicate (n+1) u
  have ok : Valid (wrap u).length copies := by
    intro x m
    have eq : x = u := (List.mem_replicate.mp m).2
    rw [eq]
    exact ⟨law,Nat.le_refl _⟩
  have all : Valid (wrap u).length (u :: copies) := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨law,Nat.le_refl _⟩
    · exact ok x m
  have size (i : Nat) : (wire (List.replicate i u)).length = i * (wrap u).length := by
    induction i with
    | zero => simp [wire]
    | succ i ih =>
      rw [List.replicate_succ]
      change (wrap u ++ wire (List.replicate i u)).length = _
      rw [List.length_append,ih,Nat.succ_mul,Nat.add_comm]
  obtain ⟨p,parsed,_⟩ := Reencode.roundtrip law
  refine ⟨u::copies,[p],wire copies,all,?_,rfl,?_⟩
  · change gather 1 [] [wrap u ++ wire copies] = _
    simp [gather,drain,accept law (bytes ok) parsed]
  · unfold copies
    rw [size]
    have sizeU := (wireSize law).2
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))

-- A concrete accepted frame makes the fixed-size family nonempty.
private def one := wrap [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]

theorem surplus :
    ∃ c, ∀ n : Nat, ∃ fs ps t, Valid c fs ∧
      gather 1 [] [wire fs] = (ps,t) ∧ ps.length = 1 ∧ n < t.length := by
  have clean : Bytes one := by
    unfold one wrap
    apply StreamCut.appendBytes _ (trailer _).1
    simp [mark,Bytes]
  have ok : (readChecked one).isSome := by decide +kernel
  obtain ⟨⟨p,r⟩,read⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨u,legal,_,_⟩ := (exactWire clean).mp read
  exact ⟨_,atLimit legal⟩

theorem sharp {u : List Nat} (legal : PacketList.legal u) :
    ∃ cs : Frames, let cap := (wrap u).length
          Valid cap [u] ∧ cs.flatten <+: wire [u] ∧
          gather 1 [] cs = ([],cs.flatten) ∧ cs.flatten.length = cap - 1 := by
  let raw := (wrap u).take ((wrap u).length-1)
  have short : (wrap u).length - 1 < (wrap u).length := by
    rw [(wireSize legal).2]
    omega
  have fail : readChecked raw = none := strictCut legal _ short
  refine ⟨[raw],?_,?_,?_,?_⟩
  · intro f m
    simp at m
    subst f
    exact ⟨legal,Nat.le_refl _⟩
  · simp [wire,raw,List.take_prefix]
  · simp [gather,drain,fail]
  · simp [raw]

theorem passOn (k : Nat) (left right : Frames) (e : gather k [] left = (ps,t))
    (met : ps.length = k) :
    gather k [] (left ++ right) = (ps, t ++ right.flatten) := by
  rw [joinChunks,e]
  simp [met,exhausted]

#guard (splitTail 1 [] [7,8]) == ([7,8],[])
#guard (splitTail 0 [] [7,8]) == ([],[7,8])
#guard (gather 1 [] [one.dropLast]).2.length == one.length - 1
#guard (gather 1 [] [one,one,one]).2 == one ++ one
#guard (gather 1 [] [List.replicate 200 0]).2.length == 200
end Cells.SharedGraph.Multiple.CheckedStream.Buffer
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.bytes
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.partialTail
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.prefixBytes
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.liveBound
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.handoff
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.inputBound
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.noBound
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.atLimit
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.surplus
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.sharp
#print axioms Cells.SharedGraph.Multiple.CheckedStream.Buffer.passOn
