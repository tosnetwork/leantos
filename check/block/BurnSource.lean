import Blackhole
namespace BurnFlow.Flow.Blackhole.Source

abbrev Address := BitVec 256
abbrev Config := Option (Option Address)
structure Message where
  chain : Int
  destination : Address
  value : Coin
  extra : Coin

def valueIn (v : Nat) (m : Message) : Nat :=
  m.value.toNat + (if v < 12 then m.extra.toNat else 0)

def admitted (v : Nat) (m : Message) :=
  if v < 12 then valueIn v m < 2^120 else m.extra.toNat ≤ 3

def prepare (v : Nat) (m : Message) : Option Coin :=
  if 12 ≤ v then
    if m.extra.toNat > 3 then none else some m.value
  else if m.value.toNat + m.extra.toNat < 2^120 then
    some (amount (m.value.toNat + m.extra.toNat))
  else none

-- The first field is the fresh transaction's recorded burn, the second
-- the remaining inbound balance immediately before the first credit phase.
def take (cfg : Config) (m : Message) (balance : Coin) : Coin × Coin :=
  match cfg with
  | none => (0,balance)
  | some target =>
    if m.chain = -1 ∧ balance.toNat ≠ 0 ∧ target = some m.destination
    then (balance,0) else (0,balance)

def execute (v : Nat) (cfg : Config) (m : Message) :=
  (prepare v m).map (take cfg m)

def selected (cfg : Config) (m : Message) :=
  decide (m.chain = -1 ∧ cfg = some (some m.destination))

def pair (v : Nat) (cfg : Config) (m : Message) : Coin × Coin :=
  let coins := amount (valueIn v m)
  if selected cfg m then (coins,0) else (0,coins)

theorem precheck (v : Nat) (m : Message) :
    (prepare v m).isSome = true ↔ admitted v m := by
  by_cases old : v < 12
  · simp only [prepare,admitted,valueIn,old,Nat.not_le.mpr old,ite_false,ite_true]
    split <;> simp_all
  · simp only [prepare,admitted,old,Nat.le_of_not_lt old,ite_false,ite_true]
    split <;> simp_all

theorem funding (v : Nat) (m : Message) (ok : admitted v m) :
    prepare v m = some (amount (valueIn v m)) ∧
    (amount (valueIn v m)).toNat = valueIn v m := by
  by_cases old : v < 12
  · simp [admitted,old,valueIn] at ok
    simp [prepare,valueIn,old,Nat.not_le.mpr old,ok,amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok]
  · have h : m.extra.toNat ≤ 3 := by simpa [admitted,old] using ok
    simp [prepare,valueIn,old,Nat.le_of_not_lt old,Nat.not_lt.mpr h,amount]

theorem source (v : Nat) (cfg : Config) (m : Message) (ok : admitted v m) :
    execute v cfg m = some (pair v cfg m) := by
  rw [execute,(funding v m ok).1,Option.map_some]
  cases cfg with
  | none => simp [take,pair,selected]
  | some target =>
    by_cases z : (amount (valueIn v m)).toNat = 0
    · have eq : amount (valueIn v m) = 0 := BitVec.eq_of_toNat_eq z
      simp [take,pair,eq]
    · simp [take,pair,selected,z]

theorem recorded (v : Nat) (cfg : Config) (m : Message) (ok : admitted v m) :
    (pair v cfg m).1.toNat = if selected cfg m then valueIn v m else 0 := by
  unfold pair
  split <;> simp [(funding v m ok).2]

theorem localSum (v : Nat) (cfg : Config) (m : Message) (ok : admitted v m) :
    (pair v cfg m).1.toNat + (pair v cfg m).2.toNat = valueIn v m := by
  unfold pair
  split <;> simp [(funding v m ok).2]

def credits (v : Nat) (cfg : Config) (ms : List Message) :=
  ms.map (fun m => (pair v cfg m).1)

def unspent (v : Nat) (cfg : Config) (ms : List Message) :=
  ms.map (fun m => (pair v cfg m).2)

theorem observed (v : Nat) (cfg : Config) (ms : List Message) (ok : ∀ m ∈ ms, admitted v m) :
    ms.mapM (execute v cfg) = some (ms.map (pair v cfg)) ∧
    total (credits v cfg ms) + total (unspent v cfg ms) = (ms.map (valueIn v)).sum := by
  induction ms with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    have h := ok m (by simp)
    obtain ⟨run,bal⟩ := ih (fun x hx => ok x (by simp [hx]))
    constructor
    · simp [source v cfg m h,run]
    · have one := localSum v cfg m h
      simp only [credits,unspent,total,List.map_cons,List.sum_cons] at bal ⊢
      omega

theorem toBlock (v : Nat) (target : Option Address) (ms ns : List Message)
    (ok : ∀ m ∈ ms, admitted v m) (same : ms.Perm ns)
    (n d : BitVec 32) (a b f c reward : Coin)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (gross : a.toNat+f.toNat+reward.toNat+b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat)
    (room : feeLoss n d a b f c + total (credits v (some target) ms) < 2^120) :
    ∃ left right loss keep,
      ms.mapM (execute v (some target)) = some left ∧
      ns.mapM (execute v (some target)) = some right ∧
      builder n d a b f c reward (left.map Prod.fst) = some (loss,keep) ∧
      validator n d a b f c reward (right.map Prod.fst) = some (loss,keep) ∧
      loss < 2^120 ∧ keep < 2^120 ∧
      keep + loss + total (left.map Prod.snd) =
        a.toNat+f.toNat+reward.toNat+b.toNat + (ms.map (valueIn v)).sum := by
  obtain ⟨read,bal⟩ := observed v (some target) ms ok
  have valid : ∀ m ∈ ns, admitted v m := fun m h => ok m (same.mem_iff.mpr h)
  have read' := (observed v (some target) ns valid).1
  obtain ⟨loss,keep,_,build,check,lim,k,s⟩ := netCredits n d a b f c reward pos half small
    gross sub (credits v (some target) ms) (credits v (some target) ns) (same.map _) room
  refine ⟨_,_,_,_,read,read',?_,?_,lim,k,?_⟩
  · simpa [credits,Function.comp_def] using build
  · simpa [credits,Function.comp_def] using check
  · rw [s,List.map_map,←bal]
    simp [unspent,Function.comp_def,Nat.add_assoc]

theorem miss (v : Nat) (m : Message) (target : Address)
    (ok : admitted v m) (different : target ≠ m.destination) :
    execute v (some (some target)) m = some (0,amount (valueIn v m)) := by
  simp [source v _ m ok,pair,selected,different]

theorem zero (v : Nat) (m : Message) (cfg : Config)
    (ok : admitted v m) (empty : valueIn v m = 0) :
    execute v cfg m = some (0,0) := by
  simp [source v _ m ok,pair,empty,amount]

private def exampleMsg : Message := ⟨-1, 0x1001, 7, 3⟩
#guard execute 12 (some (some 0x1001)) exampleMsg == some (7,0)
#guard execute 11 (some (some 0x1001)) exampleMsg == some (10,0)
#guard execute 12 (some (some 0x1000)) exampleMsg == some (0,7)
#guard execute 12 (some (some 0x1001)) {exampleMsg with chain := 0} == some (0,7)
#guard execute 12 (some (some 0x1001)) {exampleMsg with value := 0} == some (0,0)
#guard execute 11 (some (some 0x1001)) {exampleMsg with value := 0} == some (3,0)
#guard execute 12 (some none) exampleMsg == some (0,7)
#guard execute 12 none exampleMsg == some (0,7)
#guard (execute 12 none {exampleMsg with extra := 4}).isNone

end BurnFlow.Flow.Blackhole.Source
#print axioms BurnFlow.Flow.Blackhole.Source.precheck
#print axioms BurnFlow.Flow.Blackhole.Source.funding
#print axioms BurnFlow.Flow.Blackhole.Source.source
#print axioms BurnFlow.Flow.Blackhole.Source.recorded
#print axioms BurnFlow.Flow.Blackhole.Source.localSum
#print axioms BurnFlow.Flow.Blackhole.Source.observed
#print axioms BurnFlow.Flow.Blackhole.Source.toBlock
#print axioms BurnFlow.Flow.Blackhole.Source.miss
#print axioms BurnFlow.Flow.Blackhole.Source.zero
