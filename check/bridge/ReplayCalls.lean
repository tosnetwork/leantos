namespace ReplayCalls
open Machine Machine.Digests
abbrev Tokens := List Nat

-- Result words are opaque. Charge each event before exposing any output.
abbrev Obs := Nat × Nat × List Nat
def loop (g code : Nat) (res : List Nat) (u : Nat) : List Nat → Obs
 | [] => if code ≠ 0 then (code,u,[0]) else (0,u,res)
 | f::fs => if u+f>g then (14,u+f,[u+f]) else loop g code res (u+f) fs

theorem cost (g code : Nat) (res : List Nat) (u : Nat) (fs : List Nat) (paid : u≤g) :
    loop g code res u fs =
      let used := Page.charge g u fs
      if g < used then (14,used,[used]) else if code ≠ 0 then (code,used,[0]) else (0,used,res) := by
  induction fs generalizing u with
  | nil => simp [loop,Page.charge,Nat.not_lt.mpr paid]
  | cons f fs ih =>
    by_cases h : g < u+f
    · simp [loop,Page.charge,h]
    · simp [loop,Page.charge,h,ih (u+f) (by omega)]

def check (p : Meter) (fs : List Nat) (code : Nat) (res : List Nat) (limit : Nat) :=
  decide (p.fees=fs ∧ p.code=code ∧ (if code=0 then p.result else [0])=res ∧ fs.sum<limit)

theorem row (p : Meter) (fs : List Nat) (code : Nat) (res : List Nat) (limit : Nat)
    (ok : check p fs code res limit = true) (g : Nat) :
    loop g code res 0 fs = settle p g ∧ (loop g code res 0 fs).2.1 < limit := by
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨h1,h2,h3,h4⟩ := ok
  subst fs code res
  have h : loop g p.code (if p.code=0 then p.result else [0]) 0 p.fees = settle p g := by
    rw [cost _ _ _ _ _ (by omega)]
    by_cases e : p.code=0 <;> simp [settle,e]
  rw [h]
  exact ⟨rfl,Nat.lt_of_le_of_lt (noWrap p g _ (Nat.le_refl _)) h4⟩

def extra (g t b : Nat) (data : List Nat) : Option Obs :=
  if t=2 ∨ g<34 ∨ b≤g-34 then
    let u := if g<34 then 34 else 34+b+(if t=2 then 50 else 5)
    some (if g<u then (14,u,[u]) else if t=2 then (2,84,[0]) else (0,u,data))
  else none

theorem extraEq (k t g : Nat) :
    extra g t (VMExtensions.price k t) (VMExtensions.meter k t).result =
      if VMExtensions.admissible k t g then some (VMExtensions.run k t g) else none := by
  by_cases e : t=2
  · subst t
    have gate : g < 34 ∨ 34 ≤ g := by omega
    simp [gate,extra,VMExtensions.admissible,VMExtensions.price,VMExtensions.run,Page.charge]
    repeat' first | rfl | omega | split
  · simp only [extra,e,VMExtensions.meter,VMExtensions.run,VMExtensions.admissible,Page.charge]
    simp only [Bool.or_eq_true,decide_eq_true_eq, Nat.zero_add, false_or, ite_false]
    repeat' first | rfl | omega | split

def bill (p : Meter) (g : Nat) := loop g p.code p.result 0 p.fees

theorem billExact (p : Meter) (g : Nat) : bill p g = settle p g := by
  unfold bill
  rw [cost _ _ _ _ _ (by omega)]
  rfl

theorem accepts (p : Meter) (g : Nat) (out : Obs) :
    receipt p g out ↔ bill p g = out := by
  rw [billExact,receiptIff]

theorem opaqueResult (p : Meter) (g : Nat) (data : Tokens) :
    bill {p with result := data} g =
      let r := bill p g
      if r.1 = 0 then (0,r.2.1,data) else r := by
  simp only [billExact,settle]
  split
  · rfl
  · split
    · simp
    · rfl

-- Mirror the selector and budget guards before the narrower host casts.
def allowed (op : Nat) (args : Tokens) : Bool :=
  match op,args with
  | 2041,[k,s,x,t,g] => k < 10 && s < 16 && t ≤ 2 && g ≤ 800 &&
     x < ([1,6,6,6,4,4,4,5,4,1][k]?.getD 0) && (k == 9 || s == 0) &&
     (t == 0 || (k > 0 && s == 0 && x == 0))
  | 2042,[k,t,g] => k < 18 && t < 6 && g ≤ 4000 && (k != 12 || t == 0) &&
     (if k < 6 then k != 3 || t != 2 else t != 3 && (t != 2 || k == 10 || k == 16))
  | 2043,[k,t,g] => k < 24 && t < 4 && g ≤ 100000 &&
     (![9,18,23].contains k || t == 0) && (![6,10,15,19].contains k || t != 1)
  | 2044,[k,t,g] => k < 7 && t < 3 && g ≤ 100000

  | _,_ => false

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  if allowed op args then
    match op,args with
    | 2041,[k,s,x,t,g] =>
      some (ReplayState.tagged key (if raw then bill (Digests.meter k s x t) g
        else Digests.run k s x t g))
    | 2042,[k,t,g] =>
      some (ReplayState.tagged key (if raw then bill (PublicOps.meter k t) g
        else PublicOps.run k t g))
    | 2043,[k,t,g] =>
      some (ReplayState.tagged key (if raw then bill (PairingOps.meter k t) g
        else PairingOps.run k t g))
    | 2044,[k,t,g] =>
      (if raw then extra g t (VMExtensions.price k t) (VMExtensions.meter k t).result
       else if VMExtensions.admissible k t g then some (VMExtensions.run k t g)
       else none).map (ReplayState.tagged key)
    | _,_ => none
  else if 2041 ≤ op ∧ op ≤ 2044 then none else ReplayPayload.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split <;> simp [billExact,Digests.asMeter,PublicOps.asMeter,PairingOps.asMeter,extraEq]
  · rw [ReplayPayload.routeExact]

end ReplayCalls
#print axioms ReplayCalls.cost
#print axioms ReplayCalls.row
#print axioms ReplayCalls.extraEq
#print axioms ReplayCalls.billExact
#print axioms ReplayCalls.accepts
#print axioms ReplayCalls.opaqueResult
#print axioms ReplayCalls.routeExact
