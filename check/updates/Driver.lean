import Gate
open Gate

-- A name and an axiom report alone would accept a theorem weakened to True.
-- Elaborate the expected statement of every audited theorem as well.
example (e f a l m s : Bool) (n : Nat) :
    (route e f a l m s n).factory = (e && !f) ∧
    (route e f a l m s n).loader = (e && !f && a) := attempts e f a l m s n
example (e f a l m s : Bool) (n : Nat) :
    (route e f a l m s n).fallback =
      (e && (f || !a || !l || (!s && m && n != 0))) := fallback e f a l m s n
example (n : Nat) :
    route true false true true true false (n+1) = ⟨true,true,1,true⟩ := firstMiss n
example (m : Bool) (n : Nat) :
    route true false true true m true n = ⟨true,true,0,false⟩ ∧
    route true false true true m false 0 = ⟨true,true,0,false⟩ := noCall m n
example (n : Nat) :
    route true false true true false false n = ⟨true,true,n,false⟩ := allCalls n
example (m d : Nat) (k : Prop) (one : weight m = 1)
    (ok : pre m d k) (no : ¬k) : 0 < d := positive m d k one ok no
example (d : Nat) (k : Prop) (h : d < 3) :
    Gate.read (2^d) d ∧ (pre (2^d) d k ↔ d ≠ 0 ∨ k) := exactUnit d k h
example {α : Type} (ks req : List α)
    (h : ∀ k ∈ req, pre 1 0 (k ∈ ks)) : req ⊆ ks := coverage ks req h
example {α : Type} (m d : Nat) (key : Nat → α) (known : List α) :
    (Gate.read m d ∧ pre m d (key d ∈ known) ∧ key (weight m - 1) ∉ known) ↔
    (Gate.read m d ∧ weight m ≠ d+1 ∧ key (weight m - 1) ∉ known) := unknown m d key known
example : Gate.read 3 0 ∧ pre 3 0 False := composite
example (x y a b : Bool) : enters (decideStage x y a b) = (x && y) := entry x y a b
example (x y a b : Bool) : decideStage x y a b = .ok ↔ (x && y && a && b) = true :=
  success x y a b
example (x y a b f p l m s : Bool) (n : Nat) (h : (x && y) = false) :
    route (enters (decideStage x y a b)) f p l m s n = ⟨false,false,0,false⟩ :=
  early x y a b f p l m s n h

def main : IO Unit := do
  for line in (← IO.FS.lines "inputs.txt") do
    match (line.splitOn " ").map String.toNat! with
    | [file,prior,lt,time,fake,a,l,m,s,n] =>
      let phase := decideStage (file==1) (prior==1) (lt==1) (time==1)
      let code := match phase with
        | .ok => 0
        | .file => 1
        | .prior => 2
        | .header => 3
      let t := route (enters phase) (fake==1) (a==1) (l==1) (m==1) (s==1) n
      IO.println s!"{code} {t.factory.toNat} {t.loader.toNat} {t.calls} {t.fallback.toNat}"
    | _ => throw (IO.userError "invalid trace")
