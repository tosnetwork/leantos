-- Appended to the shared decisions and record terms by decision_map.py.
namespace CommitteeDriver
open Simplex Certificates DecisionMap
def cert (ws : List Nat) (n : Nat) : Bool :=
  let c : Simplex.Committee := ⟨ws.length,fun i => ws[i]⟩
  let code := Certificates.check c 5 (List.range n)
  code > 0 && code % 2 == 0

def rawQ (t : Nat) := t-t/3
theorem quorum (t : Nat) :
    rawQ t = algorithm t ∧ algorithm t = threshold t ∧ rawQ t ≤ t := by
  unfold rawQ algorithm threshold
  omega

def enough (x t : Nat) := if x ≥ rawQ t then 1 else 0
theorem reached (x t : Nat) :
    enough x t = common_enough x t ∧ enough x t = (decide (threshold t ≤ x)).toNat := by
  unfold enough
  rw [(quorum t).1,(quorum t).2.1]
  unfold common_enough
  by_cases ok : threshold t ≤ x
  · have h := (threshold_le_iff x t).mp ok
    simp [ok, Nat.not_lt.mpr h]
  · have h : 3*x < 2*t := by rw [threshold_le_iff] at ok; omega
    simp [ok,h]

def rawBounds (t f d : Nat) :=
  let slack := t/3
  2 * (if f < t-slack-slack then 1 else 0) + (if f+d ≤ slack then 1 else 0)
theorem bounded (t f d : Nat) (ok : f+d ≤ t) : rawBounds t f d = Certificates.bounds t f d := by
  rw [Certificates.margins t f d ok]
  unfold rawBounds
  dsimp
  split <;> split <;> split <;> omega

def lookup (c : Committee) (i : Nat) :=
  if h : i < c.n then c.weight ⟨i,h⟩ else 0

def rawAdd (n i sum w : Nat) (seen : Bool) :=
  if i ≥ n ∨ seen ∨ w = 0 then false else if w > cap-sum then false else true

theorem admitted (n i sum w : Nat) (seen : Bool) :
    rawAdd n i sum w seen = decide (common_admitId i n seen sum w = 1) := by
  unfold rawAdd common_admitId cap
  grind

abbrev State := Option (List Nat × Nat)
def update (c : Committee) (i : Nat) : State → State
  | none => none
  | some (ids,k) =>
    let w := lookup c i
    if rawAdd c.n i k w (decide (i ∈ ids)) then some (i::ids,k+w) else none

def observed (c : Committee) (ids : List Nat) : State :=
  if Certificates.valid c ids then some (ids, weight c ids) else none

theorem tailOK (c : Committee) (i : Nat) (ids : List Nat) (h : Certificates.valid c (i::ids)) :
    Certificates.valid c ids := by
  obtain ⟨nd,positive,limit⟩ := h
  obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
  obtain ⟨bound,_⟩ := positive i (by simp)
  rw [newWeight c ids ⟨i,bound⟩ fresh] at limit
  exact ⟨unique,fun j hj => positive j (by simp [hj]), by omega⟩

theorem one (c : Committee) (i : Nat) (ids : List Nat) :
    update c i (observed c ids) = observed c (i::ids) := by
  by_cases prior : Certificates.valid c ids
  · have look : ∀ h : i < c.n, lookup c i = c.weight ⟨i,h⟩ := fun h => by simp [lookup,h]
    simp only [observed,prior,↓reduceIte,update,admitted,appendId c ids prior i _ look]
    split
    · rename_i good
      have fresh := (List.nodup_cons.mp good.1).1
      obtain ⟨h,_⟩ := good.2.1 i (by simp)
      simp [newWeight c ids ⟨i,h⟩ fresh,look h]
    · simp
  · have bad : ¬ Certificates.valid c (i::ids) := fun h => prior (tailOK _ _ _ h)
    simp [observed,prior,bad,update]

theorem emptyWeight {n : Nat} (w : Fin n → Nat) (xs : List (Fin n)) : tally w [] xs = 0 := by
  induction xs <;> simp_all [tally]

theorem stream (c : Committee) (ids : List Nat) :
    ids.foldr (update c) (some ([],0)) = observed c ids := by
  induction ids with
  | nil => simp [observed,Certificates.valid,weight,emptyWeight]
  | cons i ids ih => rw [List.foldr_cons,ih,one]

theorem sameWeight {n : Nat} (w : Fin n → Nat) (ids : List Nat) (xs : List (Fin n)) :
    tally w ids.reverse xs = tally w ids xs := by
  induction xs <;> simp_all [tally]

theorem sameValid (c : Committee) (ids : List Nat) :
    Certificates.valid c ids.reverse ↔ Certificates.valid c ids := by
  simp [Certificates.valid,weight,sameWeight,(List.reverse_perm ids).nodup_iff]

def rawCheck (c : Committee) (total : Nat) (ids : List Nat) :=
  match ids.foldl (fun s i => update c i s) (some ([],0)) with
  | none => 0
  | some (_,k) => 1 + 2*k + enough k total

theorem result (c : Committee) (total : Nat) (ids : List Nat) :
    rawCheck c total ids = Certificates.check c total ids := by
  unfold rawCheck
  rw [← List.foldr_reverse (f:=update c),stream,observed]
  have h : weight c ids.reverse = weight c ids := sameWeight _ _ _
  simp only [sameValid,Certificates.check,h]
  by_cases ok : Certificates.valid c ids
  · simp only [ok,↓reduceIte,(reached _ _).2]
    by_cases pass : threshold total ≤ weight c ids <;> simp [pass,Nat.add_comm];rw [← Nat.add_assoc]
  · simp [ok]

theorem representable (c : Committee) (total : Nat) (ids : List Nat) :
    rawCheck c total ids < 2^64 := by
  rw [result,Certificates.check]
  split
  · rename_i ok
    have le := ok.2.2
    unfold cap at le
    split <;> omega
  · decide

def prefixWeight (a b n : Nat) := ((List.range n).map (fun i => if i = 0 then a else b)).sum

theorem prefixOld : ∀ n : Fin 4,
    enough (prefixWeight 3 1 n) 5 = (cert [3,1,1] n).toNat ∧ prefixWeight 3 1 n ≤ 5 := by decide
theorem prefixLive : ∀ n : Fin 4,
    enough (prefixWeight 1 2 n) 5 = (cert [1,2,2] n).toNat ∧ prefixWeight 1 2 n ≤ 5 := by decide

def admit (f a : Bool) (s v : Nat) :=
  if !f || !a then 0 else if s ≠ 9 ∨ v ≠ 4 then 0 else 1

def window (e q : Bool) (d w t : Nat) :=
  if !e || !q then 0 else if d*3+w*2 ≤ t then 1 else 0

theorem gate (f a : Bool) (s v : Nat) :
    admit f a s v = common_admit f a 9 4 s v ∧
    admit f a s v = (f && a && Handover.accepts ⟨9,4⟩ ⟨s,v⟩).toNat := by
  cases f <;> cases a <;> simp [admit,common_admit,Handover.accepts,Bool.toNat] <;> grind

theorem final (e q : Bool) (d w t : Nat) :
    window e q d w t = common_window e q d w t ∧
    window e q d w t = (e && q && decide (3*d+2*w ≤ t)).toNat := by
  cases e <;> cases q <;> simp [window,common_window,Nat.mul_comm,Bool.toNat] <;> grind

theorem fits (d w : Nat) (hd : d < 2^32) (hw : w < 2^32) : d*3+w*2 < 2^64 := by omega

def rawEpoch (k p a s v n e d w t : Nat) :=
  let old := enough (prefixWeight 3 1 p) 5
  let accept := admit (old == 1) (a == 1) s v
  let live := enough (prefixWeight 1 2 n) 5
  let done := window (accept == 1 && e == 1) (live == 1) d w t
  [k,old,accept,live,done]

def epoch (k p a s v n e d w t : Nat) :=
  let boundary := cert [3,1,1] p
  let accepted := boundary && a == 1 && Handover.accepts ⟨9,4⟩ ⟨s,v⟩
  let live := cert [1,2,2] n
  let done := accepted && live && e == 1 && decide (3*d + 2*w ≤ t)
  [k,boundary.toNat,accepted.toNat,live.toNat,done.toNat]

theorem handover (k p a s v n e d w t : Nat) (hp : p ≤ 3) (hn : n ≤ 3) :
    rawEpoch k p a s v n e d w t = epoch k p a s v n e d w t := by
  have one : enough (prefixWeight 3 1 p) 5 = (cert [3,1,1] p).toNat := (prefixOld ⟨p, by omega⟩).1
  have two : enough (prefixWeight 1 2 n) 5 = (cert [1,2,2] n).toNat := (prefixLive ⟨n, by omega⟩).1
  have eq (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl
  simp only [rawEpoch,epoch,one,two,eq,(gate _ _ _ _).2,(final _ _ _ _ _).2]
  rw [Bool.and_right_comm _ (e == 1)]

-- The parser and stdout rendering below are shared assumptions.
abbrev Args := List String
abbrev Report := Bool × String

def decimal (bits : Nat) (raw : String) : Option Nat := do
  let digits := (raw.dropPrefix "+").toString.toList
  guard (!digits.isEmpty && digits.all Char.isDigit)
  let x ← (raw.dropPrefix "+").toString.toNat?
  guard (x < 2^bits)
  return x

def line (xs : List Nat) := String.intercalate " " (xs.map toString) ++ "\n"

def rows (parse : String → Args → Option (String × Args)) :
    Nat → Args → Report
  | _, [] => (true,"")
  | 0, _::_ => (false,"")
  | n+1, k::xs =>
    match parse k xs with
    | none => (false,"")
    | some (out,rest) =>
      let next := rows parse n rest
      (next.1,out ++ next.2)

def run (parse : String → Args → Option (String × Args)) (xs : Args) :=
  rows parse xs.length xs

def quota (f : Nat → Nat) (key : String) (xs : Args) : Option (String × Args) := do
  let t ← decimal 64 key
  return (line [t,f t],xs)

theorem thresholdCommand (args : Args) : run (quota rawQ) args = run (quota threshold) args := by
  have eq : rawQ = threshold := funext fun t => (quorum t).1.trans (quorum t).2.1
  rw [eq]

def checkedEpoch (raw : Bool) (k p a s v n e d w t : Nat) :=
  if p ≤ 3 ∧ n ≤ 3 ∧ a ≤ 1 ∧ e ≤ 1 then
    some (line ((if raw then rawEpoch else epoch) k p a s v n e d w t))
  else none

def ten (raw : Bool) (args : Args) : Option String := do
  let [k,p,a,s,v,n,e,d,w,t] ← (args.take 10).mapM (decimal 32) | none
  checkedEpoch raw k p a s v n e d w t

theorem epochCommand (args : Args) : ten true args = ten false args := by
  have eq : checkedEpoch true = checkedEpoch false := by
    funext k p a s v n e d w t
    unfold checkedEpoch
    split
    · rename_i valid
      exact congrArg (fun x => some (line x)) (handover _ _ _ _ _ _ _ _ _ _ valid.1 valid.2.1)
    · rfl
  unfold ten
  rw [eq]

def checkedBounds (raw : Bool) (t f d : Nat) :=
  if f+d ≤ t then some (if raw then rawBounds t f d else Certificates.bounds t f d)
  else none

def groupN (n : Nat) (xs : Args) : Option (List Nat × Args) := do
  guard (n ≤ xs.length)
  return (← (xs.take n).mapM (decimal 64),xs.drop n)

def certRow (raw : Bool) (k : String) (xs : Args) : Option (String × Args) := do
  let nToken::tToken::rest := xs | none
  let n ← decimal 64 nToken
  let t ← decimal 64 tToken
  guard (0 < t ∧ t ≤ cap)
  if n = 0 then
    let ([f,d],tail) ← groupN 2 rest | none
    let out ← checkedBounds raw t f d
    return (k ++ " " ++ line [out],tail)
  else
    let (ws,m::after) ← groupN n rest | none
    let count ← decimal 64 m
    let (ids,tail) ← groupN count after
    let c : Committee := ⟨ws.length,fun i => ws[i]⟩
    let out := if raw then rawCheck c t ids else Certificates.check c t ids
    return (k ++ " " ++ line [out],tail)

theorem certCommand (args : Args) : run (certRow true) args = run (certRow false) args := by
  have ok : checkedBounds true = checkedBounds false := by
    funext t f d
    unfold checkedBounds
    split
    · rename_i h
      exact congrArg some (bounded t f d h)
    · rfl
  have eq : certRow true = certRow false := by
    funext k xs
    unfold certRow
    simp only [ok,result,↓reduceIte,Bool.false_eq_true]
  rw [eq]

theorem anttThreshold (t : Nat) : common_thresholdResult t = threshold t := by
  unfold common_thresholdResult threshold
  omega

theorem anttBounds (t f d : Nat) (ok : f+d ≤ t) :
    common_reportBounds t f d = rawBounds t f d := by
  rw [bounded _ _ _ ok,← DecisionMap.bounds]
  rfl

theorem anttCheck (c : Committee) (t : Nat) (ids : List Nat) :
    common_certResult (decide (Certificates.valid c ids)) (weight c ids) t = rawCheck c t ids := by
  rw [result]
  unfold common_certResult Certificates.check
  by_cases h : Certificates.valid c ids
  · simp only [h,decide_true,↓reduceIte,threshold_le_iff]
    split <;> split <;> omega
  · simp [h]

theorem anttHandover (k p a s v n e d w t : Nat) (hp : p ≤ 3) (hn : n ≤ 3) :
    rawEpoch k p a s v n e d w t =
     [k,common_certifiedOld p,common_transfer p a s v,common_certifiedLive n,
      common_progress p a s v n e d w t] := by
  have h : ∀ x : Fin 4, enough (prefixWeight 3 1 x) 5 = common_certifiedOld x := by decide
  have h' : ∀ x : Fin 4, enough (prefixWeight 1 2 x) 5 = common_certifiedLive x := by decide
  have b : enough (prefixWeight 3 1 p) 5 = common_certifiedOld p := h ⟨p,by omega⟩
  have l : enough (prefixWeight 1 2 n) 5 = common_certifiedLive n := h' ⟨n,by omega⟩
  have e1 : admit (common_certifiedOld p == 1) (a == 1) s v = common_transfer p a s v := by
    simp [admit,common_transfer]
    grind
  simp only [rawEpoch,b,l,e1, (final _ _ _ _ _).1]
  simp [common_progress,common_window]
  grind

-- The linear pass keeps the value found so far and steps past all remaining slots.
def walk (i j value : Nat) : List Nat → Nat
  | [] => value
  | w :: rest => walk i (j+1) (if i = j then w else value) rest

theorem lookupPass (ws : List Nat) (i j value : Nat) :
    walk i j value ws = (if j ≤ i then ws[i-j]?.getD value else value) := by
  induction ws generalizing j value with
  | nil => simp [walk]
  | cons w ws ih =>
    rw [walk,ih]
    by_cases h : i = j
    · subst j
      simp [show ¬ i+1 ≤ i by omega]
    by_cases lt : i < j
    · simp [h,show ¬ j ≤ i by omega,show ¬ j+1 ≤ i by omega]
    · have l : j+1 ≤ i := by omega
      rw [ite_eq_left l,ite_eq_right h,ite_eq_left (show j ≤ i by omega),show i-j = i-(j+1)+1 by omega]
      simp

theorem lookupWeight (ws : List Nat) (i : Nat) :
    walk i 0 0 ws = lookup ⟨ws.length,fun k => ws[k]⟩ i := by
  simp [lookupPass,lookup]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  · rename_i h
    simp [List.getElem?_eq_none (by omega : ws.length ≤ i)]

theorem reversePrior (ids : List Nat) (i : Nat) :
    (ids.reverse.any (· == i)) = decide (i ∈ ids) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

example : rawQ 6 ≠ 6-6/4 := by decide
example : rawEpoch 1 2 1 9 4 3 1 2 1 8 = [1,1,1,1,1] := by decide
example : rawEpoch 1 2 1 9 4 3 1 2 1 7 = [1,1,1,1,0] := by decide
example : rawBounds 9 2 1 = 3 := by decide
example : rawCheck ⟨1,fun _ => 4⟩ 6 [0,0] = 0 := by decide
example : rawCheck ⟨1,fun _ => 4⟩ 6 [0] = 10 := by decide
end CommitteeDriver

#print axioms CommitteeDriver.quorum
#print axioms CommitteeDriver.reached
#print axioms CommitteeDriver.admitted
#print axioms CommitteeDriver.bounded
#print axioms CommitteeDriver.stream
#print axioms CommitteeDriver.result
#print axioms CommitteeDriver.representable
#print axioms CommitteeDriver.handover
#print axioms CommitteeDriver.fits
#print axioms CommitteeDriver.thresholdCommand
#print axioms CommitteeDriver.epochCommand
#print axioms CommitteeDriver.certCommand
#print axioms CommitteeDriver.anttThreshold
#print axioms CommitteeDriver.anttBounds
#print axioms CommitteeDriver.anttCheck
#print axioms CommitteeDriver.anttHandover
#print axioms CommitteeDriver.lookupWeight
#print axioms CommitteeDriver.reversePrior
