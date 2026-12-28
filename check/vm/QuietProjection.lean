import Machine

namespace Machine.QuietProjection

-- Isolated failed cold XLOADQ on a cell, with optional DROP of the flag.
-- The payload remains opaque so the retained cell is observable by identity.
inductive Item (α : Type) where
  | cell (value : α)
  | num (value : Nat)
  deriving DecidableEq, Repr

abbrev Result (α : Type) := Nat × Nat × List (Item α)

def refusal (retain drop : Bool) (c : α) (g : Nat) : Result α :=
  let stack := if retain then [Item.cell c] else []
  if g < 26 then (14,26,[.num 26])
  else if g < 126 then (14,126,[.num 126])
  else if drop && g < 144 then (14,144,[.num 144])
  else if g < (if drop then 149 else 131) then
    let charge := if drop then 149 else 131
    (14,charge,[.num charge])
  else (0,if drop then 149 else 131,if drop then stack else stack ++ [.num 0])

def encode (x : Item α) : Int := match x with
  | .cell _ => 1
  | .num n => Int.ofNat n

def project (r : Result α) := (r.1,r.2.1,r.2.2.map encode)

theorem current (c : α) (g bits refs : Nat) :
    project (refusal false false c g) =
      OpenCell.run 26 g (OpenCell.step 0x3b 3 bits refs true) := by
  rw [OpenCell.quietFailure]
  simp [project,refusal,OpenCell.run,Literal.run]
  (repeat' split) <;> first | rfl | omega | simp [encode] <;> omega

theorem manual (c : α) (g : Nat) :
    project (refusal true false c g) = OpenCell.run 26 g (true,0,[1,0]) := by
  simp [project,refusal,OpenCell.run,Literal.run]
  (repeat' split) <;> first | rfl | omega | simp [encode] <;> omega

theorem observable (c : α) (g : Nat) (drop : Bool) :
    refusal true drop c g ≠ refusal false drop c g ↔
      (if drop then 149 else 131) ≤ g := by
  cases drop <;> simp [refusal] <;> (repeat' split) <;> simp <;> omega

theorem sameCharge (c : α) (g : Nat) (drop : Bool) :
    let a := refusal true drop c g
    let b := refusal false drop c g
    (a.1,a.2.1) = (b.1,b.2.1) := by
  cases drop <;> simp [refusal] <;> (repeat' split) <;> simp

theorem retainIdentity (c : α) (g : Nat) (h : 149 ≤ g) :
    refusal true true c g = (0,149,[.cell c]) ∧
    refusal false true c g = (0,149,[]) := by
  simp [refusal,show ¬g < 26 by omega,show ¬g < 126 by omega,
    show ¬g < 144 by omega,Nat.not_lt.mpr h]

#guard refusal true false 7 130 = (14,131,[.num 131])
#guard refusal true false 7 131 = (0,131,[.cell 7,.num 0])
#guard refusal false true 7 143 = (14,144,[.num 144])
#guard refusal true true 7 144 = (14,149,[.num 149])
#guard refusal true true 7 149 = (0,149,[.cell 7])

#print axioms current
#print axioms manual
#print axioms observable
#print axioms sameCharge
#print axioms retainIdentity

open Machine.RefFlow

/-- Gas is local to this instruction sequence. History lists earlier registered loads. -/
def cachedRefusal (initial : Cache) (history : List Nat) (key : Nat)
    (retain drop : Bool) (c : α) (g : Nat) : Result α :=
  let load := 26 + tariff (collect initial history) key
  let total := load + (if drop then 18 else 0) + 5
  let stack := if retain then [Item.cell c] else []
  if g < 26 then (14,26,[.num 26])
  else if g < load then (14,load,[.num load])
  else if drop && g < load + 18 then (14,load+18,[.num (load+18)])
  else if g < total then (14,total,[.num total])
  else (0,total,if drop then stack else stack ++ [.num 0])

theorem coldRefusal (initial : Cache) (history : List Nat) (key : Nat)
    (fresh : key ∉ history ∧ key ∉ initial) (retain drop : Bool) (c : α) (g : Nat) :
    cachedRefusal initial history key retain drop c g = refusal retain drop c g := by
  cases drop <;> simp [cachedRefusal,refusal,tariff,allVisited,fresh.1,fresh.2]

theorem historyObservable (initial : Cache) (history : List Nat) (key : Nat)
    (drop : Bool) (c : α) (g : Nat) :
    cachedRefusal initial history key true drop c g ≠
      cachedRefusal initial history key false drop c g ↔
      (if key ∈ history ∨ key ∈ initial then (if drop then 74 else 56)
       else (if drop then 149 else 131)) ≤ g := by
  by_cases hit : key ∈ history ∨ key ∈ initial
  · cases drop <;> simp [cachedRefusal,tariff,allVisited,hit] <;>
      (repeat' split) <;> simp <;> omega
  · rw [coldRefusal _ _ _ (not_or.mp hit),coldRefusal _ _ _ (not_or.mp hit),observable,ite_eq_right hit]

#print axioms coldRefusal
#print axioms historyObservable

/-- Every attempted load fails after registration. A single DROP leaves
the retained cell on top, so the next load sees the same key. -/
def attempts (retain clear : Bool) (keys : List Nat) : List Nat :=
  match keys with
  | [] => []
  | k::ks => if retain && !clear then k :: List.replicate ks.length k else k::ks

def reloadFees (extra : Bool) : List Nat → List Nat
  | [] => [5]
  | [x] => [26,x,5]
  | x::y::xs => [26,x,18] ++ (if extra then [18] else []) ++ reloadFees extra (y::xs)

def reloadGas (cache : Cache) (retain clear : Bool) (keys : List Nat) (budget : Nat) :=
  Page.charge budget 0 (reloadFees (retain && clear) (loads cache (attempts retain clear keys)))

theorem reloadSum (extra : Bool) (xs : List Nat) :
    (reloadFees extra xs).sum = 26 * xs.length + xs.sum +
      (if extra then 36 else 18) * (xs.length - 1) + 5 := by
  induction xs with
  | nil => simp [reloadFees]
  | cons x xs ih =>
    cases xs with
    | nil => simp [reloadFees]; omega
    | cons y ys =>
      cases extra <;> simp [reloadFees] at * <;> omega

theorem normalizedCost (cache : Cache) (keys : List Nat) :
    (reloadFees true (loads cache (attempts true true keys))).sum =
      (reloadFees false (loads cache (attempts false false keys))).sum +
        18 * (keys.length - 1) := by
  have size : (loads cache keys).length = keys.length := by
    induction keys generalizing cache with
    | nil => rfl
    | cons k ks ih => simp [loads,ih]
  have same (r : Bool) : attempts r true keys = keys := by cases keys <;> simp [attempts]
  have plain : attempts false false keys = keys := by cases keys <;> simp [attempts]
  rw [same,plain,reloadSum,reloadSum,size]
  simp
  omega

#print axioms reloadSum
#print axioms normalizedCost
theorem fundedReload (cache : Cache) (keys : List Nat) (retain clear : Bool) (budget : Nat)
    (ok : (reloadFees (retain && clear) (loads cache (attempts retain clear keys))).sum ≤ budget) :
    reloadGas cache retain clear keys budget =
      (reloadFees (retain && clear) (loads cache (attempts retain clear keys))).sum := by
  simpa [reloadGas,Page.charge] using Nested.funded budget 0
    (reloadFees (retain && clear) (loads cache (attempts retain clear keys))) [] (by simpa)

#print axioms fundedReload

/-- Input cells are top first. The preserved base and returned stack are bottom first.
Intermediate flags are dropped. A second DROP removes a retained cell. -/
def failedSteps (retain clear : Bool) (base : List (Item Nat)) :
    Nat → List Nat → Option (List Nat × List (Item Nat))
  | 0, cells => some ([],base ++ cells.reverse.map Item.cell)
  | _+1, [] => none
  | n+1, k::ks => do
    let kept := if retain then k::ks else ks
    if n = 0 then
      return ([k],base ++ kept.reverse.map Item.cell ++ [.num 0])
    let (reads,stack) ← failedSteps retain clear base n (if clear then ks else kept)
    return (k::reads,stack)

theorem repeatedTop (base : List (Item Nat)) (k : Nat) (ks : List Nat) (n : Nat) :
    failedSteps true false base (n+1) (k::ks) =
      some (List.replicate (n+1) k,base ++ (k::ks).reverse.map Item.cell ++ [.num 0]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [failedSteps]
    simp [ih,List.replicate_succ]

theorem failedStack (retain clear : Bool) (base : List (Item Nat)) (k : Nat) (ks : List Nat) :
    failedSteps retain clear base (ks.length+1) (k::ks) =
      some (attempts retain clear (k::ks),base ++
        (if retain then
          (if clear then [(k::ks).getLast? |>.getD 0] else (k::ks).reverse).map Item.cell
         else []) ++ [.num 0]) := by
  by_cases h : retain = true ∧ clear = false
  · obtain ⟨rfl,rfl⟩ := h
    rw [repeatedTop]
    simp [attempts,List.replicate_succ]
  induction ks generalizing k with
  | nil => cases retain <;> cases clear <;> rfl
  | cons x xs ih =>
    rw [List.length_cons,failedSteps]
    cases retain <;> cases clear <;> simp_all [attempts]

#print axioms repeatedTop
#print axioms failedStack

def reloadResult (cache : Cache) (retain clear : Bool) (base : List (Item Nat))
    (keys : List Nat) (budget : Nat) : Option (Result Nat) := do
  let (reads,stack) ← failedSteps retain clear base keys.length keys
  let used := Page.charge budget 0 (reloadFees (retain && clear) (loads cache reads))
  return if budget < used then (14,used,[.num used]) else (0,used,stack)

theorem reloadCharge (cache : Cache) (retain clear : Bool) (base : List (Item Nat))
    (keys : List Nat) (budget : Nat) :
    (reloadResult cache retain clear base keys budget).map (fun r => r.2.1) =
      some (reloadGas cache retain clear keys budget) := by
  cases keys with
  | nil => simp [reloadResult,failedSteps,reloadGas,attempts]; split <;> rfl
  | cons k ks =>
    simp [reloadResult,failedStack,reloadGas]
    grind

#print axioms reloadCharge

def reloadBill (cache : Cache) (retain clear : Bool) (keys : List Nat) :=
  reloadFees (retain && clear) (loads cache (attempts retain clear keys))

theorem reloadSuccess (cache : Cache) (retain clear : Bool) (base : List (Item Nat))
    (keys : List Nat) (g : Nat) :
    (reloadResult cache retain clear base keys g).map Prod.fst = some 0 ↔
      (reloadBill cache retain clear keys).sum ≤ g := by
  cases keys with
  | nil => simp [reloadResult,failedSteps,reloadBill,attempts,Page.threshold]; grind
  | cons k ks =>
    simp [reloadResult,failedStack,reloadBill,Page.threshold]
    grind

theorem reloadExhausted (cache : Cache) (retain clear : Bool) (base : List (Item Nat))
    (keys : List Nat) (g : Nat) (low : g < (reloadBill cache retain clear keys).sum) :
    ∃ pre cost post, reloadBill cache retain clear keys = pre ++ cost::post ∧
      pre.sum ≤ g ∧ g < pre.sum + cost ∧
      reloadResult cache retain clear base keys g =
        some (14,pre.sum + cost,[.num (pre.sum + cost)]) := by
  obtain ⟨pre,cost,post,bill,paid,over,used⟩ := Page.firstUnpaid g _ low
  refine ⟨pre,cost,post,bill,paid,over,?_⟩
  unfold reloadBill at used
  cases keys with
  | nil => simp [reloadResult,failedSteps,attempts] at used ⊢; grind
  | cons k ks => simp [reloadResult,failedStack,used,over]

/-- With a cold cache and one intervening DROP, the retaining variant
reads only the first key. Each other distinct key adds 75 to the other bill. -/
theorem singleDropGap (k : Nat) (ks : List Nat) :
    (reloadBill [] false false (k::ks)).sum + 75 =
      (reloadBill [] true false (k::ks)).sum + 75 * (collect [] (k::ks)).length := by
  have size (cache : Cache) (keys : List Nat) : (loads cache keys).length = keys.length := by
    induction keys generalizing cache with
    | nil => rfl
    | cons x xs ih => simp [loads,ih]
  have h := accounting [] (k::ks)
  have warm := known [k] (List.replicate ks.length k) (by simp)
  simp [reloadBill,attempts,reloadSum,size,loads,touch,tariff,warm.2] at *
  omega

#print axioms reloadSuccess
#print axioms reloadExhausted
#print axioms singleDropGap

theorem singleDropWindow (base : List (Item Nat)) (k : Nat) (ks : List Nat) (g : Nat) :
    let keys := k::ks
    let bill := (reloadBill [] true false keys).sum
    ((reloadResult [] true false base keys g).map Prod.fst = some 0 ∧
      (reloadResult [] false false base keys g).map Prod.fst ≠ some 0) ↔
      bill ≤ g ∧ g + 75 < bill + 75 * (collect [] keys).length := by
  dsimp only
  rw [reloadSuccess,ne_eq,reloadSuccess]
  have gap := singleDropGap k ks
  omega

#print axioms singleDropWindow
end Machine.QuietProjection
