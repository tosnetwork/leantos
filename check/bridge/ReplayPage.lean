namespace ReplayPage
open Machine
open ReplayState (answer tagged Receipt)
abbrev Tokens := List Nat

-- Command 2025 receives k, tag, x, budget. For FE, x counts available
-- payload bytes. For SETCPX it is a biased argument when the tag is 1.
def valid (k t : Nat) : Prop := k < 512 ∧
  (if k < 256 then t = 0 ∨ t = 5 else if k = 496 then t ≤ 4 else t = 0)

def fault (k t x : Nat) :=
  if k < 256 then common_pageBody k x
  else if k = 496 then common_pageStack t x else common_pageSelect (k-256)

theorem faultExact (k t x : Nat) (ok : valid k t) : fault k t x = Page.fault k t x := by
  unfold fault
  split
  · exact VMMap.pageBody k t x (by assumption)
  · split
    · subst k; exact VMMap.pageStack t x
    · rw [VMMap.pageSelect (k-256) t x (by omega),show 256+(k-256)=k by omega]

theorem nan (k x : Nat) (ok : valid k 4) : Page.fault k 4 x = 5 := by
  have eq : k = 496 := by unfold valid at ok; split at ok <;> grind
  subst k; rfl

def page (k t x g : Nat) : Receipt :=
  let f := fault k t x
  answer (common_pageCode g (t == 4) (t == 5) f)
    (common_pageCost g (t == 4) (t == 5) f) (if t = 5 then [] else [7])

theorem receipt (k t x g : Nat) (ok : valid k t) :
    page k t x g = Page.run k t x g := by
  have bad : t = 4 → Page.fault k t x ≠ 0 := by
    intro h
    subst t
    rw [nan k x ok]
    decide
  have h := VMMap.pageFinish k t x g bad
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  dsimp only at a b
  simp only [page,faultExact k t x ok,a,b]
  have bound : Page.fault k t x ≤ 7 := by
    rw [← faultExact k t x ok]
    unfold fault common_pageBody common_pageStack common_pageSelect
    grind
  unfold Page.run
  dsimp only
  generalize Page.charge _ _ _ = used
  split
  · simp [answer]
  · split
    · simp_all [answer]
      omega
    · simp [answer]

-- C++ masks after adding 16. The Rust immediate path bypasses byte 240.
def cpp (b : Nat) : Int := (((b+16)%256 : Nat) : Int) - 16
def rust (b : Nat) : Int := if b ≤ 240 then b else (b : Int) - 256

theorem immediate (b : Nat) (bounded : b < 256) (direct : b ≠ 240) :
    cpp b = rust b ∧ rust b = Page.immediate b ∧
    (common_pageIndex b : Int) = 16 + cpp b ∧
    fault (256+b) 0 0 = if b = 0 then 0 else 6 := by
  have a : cpp b = rust b := by unfold cpp rust; split <;> omega
  have b' : rust b = Page.immediate b := by unfold rust Page.immediate; split <;> split <;> omega
  refine ⟨a,b',by rw [a,b',VMMap.pageIndex],?_⟩
  rw [faultExact _ _ _ (by unfold valid;split <;> grind),Page.direct b bounded direct]

def integer (i : Int) := if i < -32768 ∨ 32767 < i then 5 else if i = 0 then 0 else 6
def tag (i : Int) := if i < -32768 ∨ 32767 < i then 2 else 1
def bias (i : Int) := if tag i = 1 then (i+32768).toNat else 0

theorem selector (i : Int) :
    valid 496 (tag i) ∧ bias i ≤ 65535 ∧
    fault 496 (tag i) (bias i) = integer i ∧ (integer i = 0 ↔ i = 0) := by
  simp [valid,tag,bias,integer,fault,common_pageStack]
  split <;> simp_all <;> grind

theorem success (k t x g : Nat) (ok : valid k t) :
    (Page.run k t x g).1 = 0 ↔
      Page.fault k t x = 0 ∧ (if t = 5 then 31 else 49) ≤ g := by
  have bad : t = 4 → Page.fault k t x ≠ 0 := by
    intro h;subst t;rw [nan k x ok];decide
  have h := congrArg Prod.fst (VMMap.pageFinish k t x g bad)
  dsimp only at h
  rw [← h]
  simp [common_pageCode,common_pageCost];grind

theorem impossible (b x g : Nat) (hi : b < 256) (ne : b ≠ 0) (direct : b ≠ 240) :
    (Page.run (256+b) 0 x g).1 ≠ 0 := by
  have ok : valid (256+b) 0 := by unfold valid;split <;> grind
  have f : Page.fault (256+b) 0 x = 6 := by
    rw [← VMMap.pageSelect b 0 x direct,VMMap.pageSelect b 0 0 direct,
      Page.direct b hi direct,ite_eq_right ne]
  simp [success _ _ _ _ ok,f]
theorem shift (b n used : Nat) (fees : List Nat) :
    Page.charge (n+b) (n+used) fees = n + Page.charge b used fees := by
  induction fees generalizing used with
  | nil => rfl
  | cons f fs ih =>
    simp only [Page.charge, Nat.add_assoc, Nat.add_lt_add_iff_left]
    split
    · rfl
    · exact ih _

def prices (k t x : Nat) :=
  (if t = 4 then [26] else []) ++ [26] ++
    (if Page.fault k t x ≠ 0 then [50] else if t = 5 then [5] else [18,5])

def settle (b used f : Nat) (stack : List Nat) (saved live : Nat) :=
  if used > b then (14,used,[used],saved)
  else if f ≠ 0 then (f,used,[0],saved)
  else (0,used,stack,live)

-- The first three operations save the old root pair and then change live c4.
-- Prefix inputs are valid, and both live and saved pairs admit commit.
theorem checkpoint (k t x b saved live : Nat) (prior : List Nat) (ok : valid k t) :
    let r := Page.run k t x b
    let fees := [26,26,26] ++ prices k t x
    settle (78+b) (Page.charge (78+b) 0 fees) (Page.fault k t x)
      ((if t = 5 then [] else [7]) ++ prior) saved live =
      (r.1,78+r.2.1,
        if r.1 = 14 then [78+r.2.1] else if r.1 = 0 then r.2.2 ++ prior else r.2.2,
        if r.1 = 0 then live else saved) := by
  have bound : Page.fault k t x ≤ 7 := by
    rw [← faultExact k t x ok]
    unfold fault common_pageBody common_pageStack common_pageSelect
    grind
  have h : Page.charge (78+b) 0 ([26,26,26] ++ prices k t x) =
      78 + Page.charge b 0 (prices k t x) := by
    rw [List.cons_append,List.cons_append,List.cons_append,List.nil_append]
    rw [Page.charge,ite_eq_right (by omega),Page.charge,ite_eq_right (by omega),
      Page.charge,ite_eq_right (by omega)]
    exact shift b 78 0 _
  dsimp only
  rw [h]
  unfold settle Page.run
  dsimp only
  simp only [← show prices k t x = (if t = 4 then [26] else []) ++ [26] ++ (if Page.fault k t x ≠ 0 then [50] else if t = 5 then [5] else [18,5]) by rfl]
  by_cases low : b < Page.charge b 0 (prices k t x)
  · simp [low]
  · by_cases fail : Page.fault k t x = 0
    · simp [low,fail]
    · simp [low,fail,show Page.fault k t x ≠ 14 by omega]

def lengthFor (op : Nat) := if op = 2025 then 4 else ReplayFlow.lengthFor op

def admit (k t x g : Nat) := decide (k < 512 ∧ t ≤ 5 ∧ x ≤ 65535 ∧ g ≤ 1000 ∧
        (if k < 256 then t = 0 ∨ t = 5 else if k = 496 then t ≤ 4 else t = 0))

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2025,[k,t,x,g] =>
    if admit k t x g then
      some (tagged key (if raw then page k t x g else Page.run k t x g))
    else none
  | _,_ => ReplayFlow.route raw key op args

theorem admission (raw : Bool) (key k t x g : Nat) :
    (route raw key 2025 [k,t,x,g]).isSome = true ↔
      valid k t ∧ x ≤ 65535 ∧ g ≤ 1000 := by
  rw [route]
  by_cases ok : admit k t x g = true
  · rw [ite_eq_left ok]
    simp only [admit,decide_eq_true_eq] at ok
    exact iff_of_true rfl ⟨⟨ok.1,ok.2.2.2.2⟩,ok.2.2.1,ok.2.2.2.1⟩
  · rw [ite_eq_right ok]
    simp only [admit,decide_eq_true_eq] at ok
    unfold valid
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    split <;> grind

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i k t x g ok
      simp only [admit,decide_eq_true_eq] at ok
      simp [receipt k t x g ⟨ok.1,ok.2.2.2.2⟩]
    · rfl
  · rw [ReplayFlow.routeExact]
end ReplayPage
#print axioms ReplayPage.faultExact
#print axioms ReplayPage.nan
#print axioms ReplayPage.receipt
#print axioms ReplayPage.immediate
#print axioms ReplayPage.selector
#print axioms ReplayPage.success
#print axioms ReplayPage.impossible
#print axioms ReplayPage.shift
#print axioms ReplayPage.checkpoint
#print axioms ReplayPage.admission
#print axioms ReplayPage.routeExact
