namespace UnsignedWord

-- A single optional plus sign and at least one ASCII decimal digit.
def body : List Char → List Char
  | '+' :: ds => ds
  | ds => ds

def value (a : Nat) (ds : List Char) :=
  ds.foldl (fun n c => n * 10 + (c.toNat - 48)) a

def scan (bits : Nat) : Nat → List Char → Option Nat
  | a, [] => if a < 2^bits then some a else none
  | a, c :: ds =>
    let b := a * 10 + (c.toNat - 48)
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ b < 2^bits then scan bits b ds else none

def read (bits : Nat) (s : String) : Option Nat :=
  let ds := body s.toList
  if ds = [] then none else scan bits 0 ds

theorem grows (a : Nat) (ds : List Char) : a ≤ value a ds := by
  induction ds generalizing a with
  | nil => exact Nat.le_refl _
  | cons c ds ih =>
    change a ≤ value (a * 10 + (c.toNat - 48)) ds
    exact Nat.le_trans (by omega) (ih _)

theorem scanIff (bits a n : Nat) (ds : List Char) :
    scan bits a ds = some n ↔
      (∀ c ∈ ds, 48 ≤ c.toNat ∧ c.toNat < 58) ∧ value a ds = n ∧ n < 2^bits := by
  induction ds generalizing a with
  | nil => simp [scan,value]; omega
  | cons c ds ih =>
    rw [scan]
    change (if _ then scan bits _ ds else none) = some n ↔ _
    simp only [List.forall_mem_cons,value,List.foldl_cons]
    split
    · rw [ih]
      unfold value
      grind
    · have h := grows (a * 10 + (c.toNat - 48)) ds
      unfold value at h
      grind

theorem readIff (bits n : Nat) (s : String) :
    read bits s = some n ↔
      let ds := body s.toList
      ds ≠ [] ∧ (∀ c ∈ ds, 48 ≤ c.toNat ∧ c.toNat < 58) ∧
      value 0 ds = n ∧ n < 2^bits := by
  simp only [read]
  split <;> simp_all [scanIff]

theorem leadingZero (bits : Nat) (ds : List Char) :
    scan bits 0 ('0' :: ds) = scan bits 0 ds := by
  have h : 0 < 2^bits := Nat.pow_pos (by decide)
  rw [scan]
  change (if 48 ≤ 48 ∧ 48 ≤ 57 ∧ 0 < 2^bits then scan bits 0 ds else none) = _
  simp [h]

theorem accepted (bits n : Nat) (s : String) :
    read bits s = some n ↔ ∃ ds : List Char,
      (s.toList = ds ∨ s.toList = '+' :: ds) ∧ ds ≠ [] ∧
      (∀ c ∈ ds, 48 ≤ c.toNat ∧ c.toNat < 58) ∧ value 0 ds = n ∧ n < 2^bits := by
  rw [readIff]
  constructor
  · intro h
    exact ⟨body s.toList, by cases s.toList with
      | nil => exact Or.inl rfl
      | cons c cs =>
        by_cases e : c = '+'
        · subst c; exact Or.inr rfl
        · left; rw [body]; simp [e], h⟩
  · rintro ⟨ds,eq,ne,digits,h,b⟩
    have a : body s.toList = ds := by
      rcases eq with eq | eq
      · rw [eq]
        match ds with
        | [] => contradiction
        | c :: rest =>
          have no : c ≠ '+' := by
            intro z
            subst c
            have := digits '+' (by simp)
            exact (by decide : ¬ 48 ≤ '+'.toNat) this.1
          rw [body]; simp [no]
      · rw [eq]; rfl
    simpa only [a] using (show ds ≠ [] ∧ (∀ c ∈ ds, 48 ≤ c.toNat ∧ c.toNat < 58) ∧
      value 0 ds = n ∧ n < 2^bits from ⟨ne,digits,h,b⟩)

def tokens (bits : Nat) : List String → List Nat → Prop
  | [], [] => True
  | s::ss, n::ns =>
    (∃ ds : List Char, (s.toList = ds ∨ s.toList = '+' :: ds) ∧ ds ≠ [] ∧
      (∀ c ∈ ds, 48 ≤ c.toNat ∧ c.toNat < 58) ∧ value 0 ds = n ∧ n < 2^bits) ∧
    tokens bits ss ns
  | _, _ => False

theorem tokensIff (bits : Nat) (ss : List String) (ns : List Nat) :
    ss.mapM (read bits) = some ns ↔ tokens bits ss ns := by
  induction ss generalizing ns with
  | nil => cases ns <;> simp [tokens]
  | cons s ss ih =>
    cases ns <;> simp [List.mapM_cons,Option.bind_eq_some_iff,tokens,accepted,ih]

theorem badToken {bits : Nat} {ss : List String} {s : String}
    (mem : s ∈ ss) (bad : read bits s = none) :
    ss.mapM (read bits) = none := by
  induction ss with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp mem with eq|h
    · subst x; simp [bad]
    · simp [ih h]

#guard read 64 "1_0" == none
#guard read 64 "+" == none
#guard read 64 "++1" == none
#guard read 64 "+00010" == some 10
#guard read 64 "18446744073709551615" == some (2^64-1)
#guard read 64 "18446744073709551616" == none
#guard read 32 "4294967295" == some (2^32-1)
#guard read 32 "4294967296" == none
end UnsignedWord

#print axioms UnsignedWord.grows
#print axioms UnsignedWord.scanIff
#print axioms UnsignedWord.readIff
#print axioms UnsignedWord.leadingZero
#print axioms UnsignedWord.accepted
#print axioms UnsignedWord.tokensIff
#print axioms UnsignedWord.badToken
