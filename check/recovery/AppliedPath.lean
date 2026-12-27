import Recovery

namespace Recovery.AppliedPath
variable {α κ υ : Type}

-- The snapshot is immutable. A link names one available handle.
structure View (α : Type) where
  next : α → Option α
  applied : α → Bool

def follow (v : View α) (a : α) : Option α :=
  (v.next a).filter v.applied

def walk (v : View α) : Nat → α → Option (List α)
  | 0, a => if (follow v a).isNone then some [] else none
  | n+1, a => match follow v a with
    | none => some []
    | some b => (walk v n b).map (b :: ·)

-- A complete witness ends at the first absent or unapplied successor.
def route (v : View α) (a : α) : List α → Prop
  | [] => follow v a = none
  | b :: bs => follow v a = some b ∧ route v b bs

def tip (a : α) : List α → α
  | [] => a
  | b :: bs => tip b bs

theorem unlinked (v : View α) (a : α) (fuel : Nat) (absent : v.next a = none) :
    walk v fuel a = some [] := by
  cases fuel <;> simp [walk,follow,absent]

theorem unapplied (v : View α) (a b : α) (fuel : Nat) (link : v.next a = some b)
    (pending : v.applied b = false) : walk v fuel a = some [] := by
  cases fuel <;> simp [walk,follow,link,Option.filter,pending]

theorem exactWalk (v : View α) (fuel : Nat) (a : α) (xs : List α) :
    walk v fuel a = some xs ↔ route v a xs ∧ xs.length ≤ fuel := by
  induction fuel generalizing a xs with
  | zero => cases h : follow v a <;> cases xs <;> simp [walk,h,route]
  | succ n ih =>
    cases h : follow v a with
    | none => cases xs <;> simp [walk,h,route]
    | some b =>
      cases xs with
      | nil => simp [walk,h,route,Option.map_eq_some_iff]
      | cons c cs =>
        simp [walk,h,route,Option.map_eq_some_iff,ih]
        grind

theorem stop (v : View α) (a : α) (xs : List α) (ok : route v a xs) :
    v.next (tip a xs) = none ∨
      ∃ b, v.next (tip a xs) = some b ∧ v.applied b = false := by
  induction xs generalizing a with
  | nil =>
    simp only [tip]
    cases h : v.next a with
    | none => exact .inl rfl
    | some b =>
      right
      refine ⟨b,rfl,?_⟩
      cases e : v.applied b <;> simp_all [route,follow]
  | cons b bs ih => exact ih b ok.2

theorem unique (v : View α) (a : α) (xs ys : List α)
    (p : route v a xs) (q : route v a ys) : xs = ys := by
  have h := (exactWalk v (max xs.length ys.length) a xs).mpr ⟨p,Nat.le_max_left ..⟩
  rw [(exactWalk v _ a ys).mpr ⟨q,Nat.le_max_right ..⟩] at h
  exact (Option.some.inj h).symm

-- At every replayed block there is one metadata write. No payload is inferred.
structure Disk (κ υ : Type) where
  kv : κ → υ
  seq : Nat

variable [DecidableEq κ]
def write (entry : α → κ × υ) (s : Disk κ υ) (a : α) : Disk κ υ :=
  ⟨fun k => if k = (entry a).1 then (entry a).2 else s.kv k,s.seq+1⟩

def Stable (entry : α → κ × υ) (kv : κ → υ) (xs : List α) :=
  ∀ a ∈ xs, kv (entry a).1 = (entry a).2

theorem onePass (entry : α → κ × υ) (kv : κ → υ) (seq : Nat)
    (xs : List α) (stable : Stable entry kv xs) :
    xs.foldl (write entry) (Disk.mk kv seq) = ⟨kv,seq+xs.length⟩ := by
  induction xs generalizing seq with
  | nil => rfl
  | cons a xs ih =>
    have same : write entry (Disk.mk kv seq) a = Disk.mk kv (seq+1) := by
      unfold write
      congr 1
      funext k
      split
      next e => rw [e,stable a (by simp)]
      · rfl
    rw [List.foldl_cons,same,ih _ (fun b hb => stable b (by simp [hb])),List.length_cons]
    congr 1
    omega

def boots (v : View α) (anchor : α) (entry : α → κ × υ) (fuel : Nat) :
    Nat → Disk κ υ → Option (Disk κ υ)
  | 0,s => some s
  | n+1,s => (walk v fuel anchor).bind fun xs =>
      boots v anchor entry fuel n (xs.foldl (write entry) s)

theorem repeated (v : View α) (a : α) (entry : α → κ × υ) (fuel n seq : Nat)
    (kv : κ → υ) (xs : List α) (path : route v a xs) (enough : xs.length ≤ fuel)
    (stable : Stable entry kv xs) :
    boots v a entry fuel n ⟨kv,seq⟩ = some ⟨kv,seq+n*xs.length⟩ := by
  induction n generalizing seq with
  | zero => simp [boots]
  | succ n ih =>
    rw [boots,(exactWalk ..).mpr ⟨path,enough⟩,Option.bind_some,onePass entry kv seq xs stable,ih]
    simp [Nat.succ_mul,Nat.add_assoc,Nat.add_comm]

theorem noMoreEffects (xs : List α) (attempts : List Event) :
    replay xs xs.length attempts = [] := by
  have endEq := Nat.le_antisymm (range (Nat.le_refl xs.length) attempts).2
    (range (Nat.le_refl xs.length) attempts).1
  have h := resumed xs xs.length attempts
  rw [endEq] at h
  simpa using h

-- The prefix traversed before a stop needs only raw link and target facts.
def linked (v : View α) (a : α) : List α → Prop
  | [] => True
  | b :: bs => v.next a = some b ∧ v.applied b = true ∧ linked v b bs

theorem witness (v : View α) (a : α) (xs : List α) :
    route v a xs ↔ linked v a xs ∧
      (v.next (tip a xs) = none ∨ ∃ b, v.next (tip a xs) = some b ∧ v.applied b = false) := by
  induction xs generalizing a with
  | nil =>
    constructor
    · exact fun h => ⟨trivial,stop v a [] h⟩
    · rintro ⟨_,h|⟨b,h,e⟩⟩
      · simp only [tip] at h
        simp [route,follow,h]
      · simp only [tip] at h
        simp [route,follow,h,Option.filter,e]
  | cons b bs ih =>
    have step : follow v a = some b ↔ v.next a = some b ∧ v.applied b = true := by
      cases e : v.next a with
      | none => simp [follow,e]
      | some c => cases t : v.applied c <;> simp [follow,e,Option.filter,t] <;> grind
    rw [route,step,ih,linked,tip]
    simp only [and_assoc]

theorem recovery (v : View α) (a : α) (entry : α → κ × υ) (fuel n seq : Nat)
    (kv : κ → υ) (xs : List α) (attempts : List Event)
    (chain : linked v a xs)
    (boundary : v.next (tip a xs) = none ∨ ∃ b, v.next (tip a xs) = some b ∧ v.applied b = false)
    (enough : xs.length ≤ fuel) (stable : Stable entry kv xs) :
    (walk v fuel a).map (tip a) = some (tip a xs) ∧
    boots v a entry fuel n ⟨kv,seq⟩ = some ⟨kv,seq+n*xs.length⟩ ∧
    replay xs xs.length attempts = [] := by
  have path := (witness v a xs).mpr ⟨chain,boundary⟩
  exact ⟨by rw [(exactWalk ..).mpr ⟨path,enough⟩]; rfl,
    repeated v a entry fuel n seq kv xs path enough stable,noMoreEffects xs attempts⟩

-- A nontrivial write illustrates why the stable-value premise is necessary.
private def exampleView : View Nat := ⟨fun i => some (i+1), fun i => i < 4⟩
#guard walk exampleView 2 1 == some [2,3]
#guard walk exampleView 1 1 == none
#guard walk exampleView 0 3 == some []
#guard (write (fun _ : Nat => (5,7)) (Disk.mk (fun _ => 0) 2) 3).kv 5 == 7
#guard (boots exampleView 1 (fun _ => (5,7)) 2 3 (Disk.mk (fun _ => 7) 2)).map Disk.seq == some 8

end Recovery.AppliedPath
#print axioms Recovery.AppliedPath.unlinked
#print axioms Recovery.AppliedPath.unapplied
#print axioms Recovery.AppliedPath.exactWalk
#print axioms Recovery.AppliedPath.stop
#print axioms Recovery.AppliedPath.unique
#print axioms Recovery.AppliedPath.onePass
#print axioms Recovery.AppliedPath.repeated
#print axioms Recovery.AppliedPath.noMoreEffects
#print axioms Recovery.AppliedPath.witness
#print axioms Recovery.AppliedPath.recovery
