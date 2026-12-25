namespace Gate

-- These are observed control-flow events, restricted to prechecked updates, valid
-- builders, correct loaded cell values and a successful final root check.
structure Trace where
  factory : Bool
  loader : Bool
  calls : Nat
  fallback : Bool
  deriving DecidableEq

def route (entered fake hasFactory hasLoader missing same : Bool) (n : Nat) : Trace :=
  if !entered then ⟨false,false,0,false⟩
  else if fake then ⟨false,false,0,true⟩
  else if !hasFactory then ⟨true,false,0,true⟩
  else if !hasLoader then ⟨true,true,0,true⟩
  else if same then ⟨true,true,0,false⟩
  else if missing && n != 0 then ⟨true,true,1,true⟩
  else ⟨true,true,n,false⟩

theorem attempts (e f a l m s : Bool) (n : Nat) :
    (route e f a l m s n).factory = (e && !f) ∧
    (route e f a l m s n).loader = (e && !f && a) := by
  cases e <;> cases f <;> cases a <;> cases l <;> cases s <;> cases m <;> cases n <;> exact ⟨rfl,rfl⟩

theorem fallback (e f a l m s : Bool) (n : Nat) :
    (route e f a l m s n).fallback =
    (e && (f || !a || !l || (!s && m && n != 0))) := by
  cases e <;> cases f <;> cases a <;> cases l <;> cases s <;> cases m <;> cases n <;> rfl

theorem firstMiss (n : Nat) :
    route true false true true true false (n+1) = ⟨true,true,1,true⟩ := by rfl

theorem noCall (m : Bool) (n : Nat) :
    route true false true true m true n = ⟨true,true,0,false⟩ ∧
    route true false true true m false 0 = ⟨true,true,0,false⟩ := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem allCalls (n : Nat) :
    route true false true true false false n = ⟨true,true,n,false⟩ := by rfl

-- The three-bit mask selects a depth for loading. The old-key check uses its
-- population count. Unit masks can disagree with it only at a positive depth.
def weight (mask : Nat) : Nat := mask%2 + (mask/2)%2 + (mask/4)%2

def read (mask depth : Nat) : Prop := mask / (2^depth) % 2 = 1

def pre (mask depth : Nat) (known : Prop) : Prop := weight mask = depth+1 → known

theorem positive (m d : Nat) (k : Prop) (single : weight m = 1)
    (passed : pre m d k) (absent : ¬ k) : 0 < d := by
  cases d with
  | zero => exact (absent (passed single)).elim
  | succ n => exact Nat.zero_lt_succ n

theorem exactUnit (d : Nat) (k : Prop) (small : d < 3) :
    read (2^d) d ∧ (pre (2^d) d k ↔ d ≠ 0 ∨ k) := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with h|h|h <;> subst d <;> simp [pre,read,weight]

-- Unit cuts at depth zero therefore cannot supply an unknown key after precheck.
-- Membership permits shared references and any multiplicity.
theorem coverage {α : Type} (ks req : List α)
    (checked : ∀ k ∈ req, pre 1 0 (k ∈ ks)) : req ⊆ ks := by
  intro key h
  exact checked key h rfl


-- The checker inspects key d when the population count equals d+1.
-- The loader asks for key (population count - 1) on a selected edge.
-- This statement includes composite masks and makes no reachability assumption.
theorem unknown {α : Type} (m d : Nat) (key : Nat → α) (known : List α) :
    (read m d ∧ pre m d (key d ∈ known) ∧ key (weight m - 1) ∉ known) ↔
    (read m d ∧ weight m ≠ d+1 ∧ key (weight m - 1) ∉ known) := by
  constructor
  · rintro ⟨h,r,n⟩
    refine ⟨h, ?_, n⟩
    intro levels
    rw [levels] at n
    exact n (r levels)
  · rintro ⟨h,r,n⟩
    exact ⟨h,fun e => (r e).elim,n⟩

theorem composite : read 3 0 ∧ pre 3 0 False := by
  simp [read,pre,weight]

inductive Verdict where
  | ok | file | prior | header
  deriving DecidableEq

def decideStage (file prior lt time : Bool) : Verdict :=
  if !file then .file else if !prior then .prior else if !lt then .header
  else if !time then .header else .ok

def enters : Verdict → Bool
  | .ok | .header => true
  | _ => false

theorem entry (file prior lt time : Bool) :
    enters (decideStage file prior lt time) = (file && prior) := by
  cases file <;> cases prior <;> cases lt <;> cases time <;> rfl

theorem success (file prior lt time : Bool) :
    (decideStage file prior lt time = .ok) ↔ (file && prior && lt && time) = true := by
  cases file <;> cases prior <;> cases lt <;> cases time <;> simp [decideStage]

theorem early (file prior lt time fake a l m s : Bool) (n : Nat)
    (stop : (file && prior) = false) :
    route (enters (decideStage file prior lt time)) fake a l m s n =
      ⟨false,false,0,false⟩ := by
  rw [entry,stop]
  rfl

end Gate
