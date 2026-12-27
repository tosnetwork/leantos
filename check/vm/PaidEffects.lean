import Machine

/-!
Effects of paid instruction bodies on a projected stack and control bank.
Each Nat payload names a supplied value. The model neither computes the
external constants nor identifies two continuations by their saved slots.
The c7 operations require a readable tuple. The missing branch is a model
failure outside the theorem domain. No automatic return is included.
-/

namespace PaidEffects

-- One fetched instruction, before implicit return, exception settlement or successor.
inductive Op where
  | null | nan | c7 | save | alt | both | same | g1 | g2 | literal
  deriving DecidableEq
open Op

structure Cont where
  id : Nat
  saved7 : Option Nat
  saved1 : Option Nat

structure State where
  stack : List Nat
  c0 : Cont
  c1 : Cont
  tuple : Option Nat

structure Values where
  nil : Nat
  nanVal : Nat
  zero1 : Nat
  zero2 : Nat
  word : Nat

def keep (x : Option Nat) (y : Nat) := x.orElse (fun _ => some y)

def save7 (c : Cont) (t : Nat) := { c with saved7 := keep c.saved7 t }

def push (s : State) (x : Nat) := { s with stack := x :: s.stack }

def body (v : Values) (s : State) : Op → Except Nat State
  | .null => .ok (push s v.nil)
  | .nan => .ok (push s v.nanVal)
  | .g1 => .ok (push s v.zero1)
  | .g2 => .ok (push s v.zero2)
  | .literal => .ok (push s v.word)
  | .same =>
    let c := { s.c0 with saved1 := keep s.c0.saved1 s.c1.id }
    .ok { s with c0 := c, c1 := c }
  | op =>
    match s.tuple with
    | none => .error 7
    | some t =>
      if op = c7 then .ok (push s t) else
      .ok { s with c0 := if op = alt then s.c0 else save7 s.c0 t,
                   c1 := if op = save then s.c1 else save7 s.c1 t }

def adds : Op → Nat
  | .same | .save | .alt | .both => 0
  | _ => 1

theorem total (s : State) (v : Values) (t : Nat) (ok : s.tuple = some t) (o : Op) :
    ∃ r, body v s o = .ok r ∧ r.tuple = some t ∧
       r.stack.length = s.stack.length + adds o ∧ r.stack.drop (adds o) = s.stack := by
  cases o <;> simp [body,ok,adds,push]

def program (v : Values) (s : State) : List Op → Except Nat State
  | [] => .ok s
  | o::os => match body v s o with
     | .error e => .error e
     | .ok r => program v r os

theorem chain (v : Values) (os : List Op) (s : State) (t : Nat) (ok : s.tuple = some t) :
    ∃ r, program v s os = .ok r ∧ r.tuple = some t ∧
      r.stack.length = s.stack.length + (os.map adds).sum ∧
      r.stack.drop ((os.map adds).sum) = s.stack := by
  induction os generalizing s with
  | nil => exact ⟨s,rfl,ok,rfl,rfl⟩
  | cons o os ih =>
    obtain ⟨u,hu,gu,lu,du⟩ := total s v t ok o
    obtain ⟨r,hr,gr,lr,dr⟩ := ih u gu
    refine ⟨r,by simp [program,hu,hr],gr,?_,?_⟩
    · simp [lr,lu,Nat.add_assoc]
    rw [List.map_cons,List.sum_cons,Nat.add_comm,← List.drop_drop,dr,du]

-- The required argument count has already been resolved. RETDATA pushes
-- the code slice before the arity check. RETALT uses the incoming depth.
def jump (code : Bool) (depth need : Nat) :=
  if depth + (if code then 1 else 0) < need then 2 else 0

theorem underflow (d n : Nat) :
    (jump false d n = 2 ↔ d < n) ∧ (jump true d n = 2 ↔ d + 1 < n) := by
  simp [jump]

-- Both roots exist and have level zero. Only depth can reject here.
def commit (l a b : Nat) := if a ≤ l && b ≤ l then 0 else 8

theorem depthLimit (l a b : Nat) : commit l a b = 8 ↔ l < a ∨ l < b := by
  simp [commit]
  omega

-- f is total gas through the target fetch. e is the positive body error.
def bill (g f e : Nat) :=
  if g < f then (-14 : Int) else if e = 0 then 0 else
    if g < f + 50 then -14 else Int.ofNat e

theorem exceptionBudget (g f e : Nat) (pos : 0 < e) :
    bill g f e = (if g < f + 50 then -14 else Int.ofNat e) := by
  unfold bill
  by_cases a : g < f
  · simp [a,show g < f + 50 by omega]
  · simp [a,show e ≠ 0 by omega]

def read (word : Nat) : Option Op :=
  if word / 65536 = 0x6d then some .null else
    match word / 256 with
    | 0x83ff => some .nan
    | 0xed47 => some .c7
    | 0xeda7 => some .save
    | 0xedb7 => some .alt
    | 0xedc7 => some .both
    | 0xedfb => some .same
    | _ =>
      match word with
      | 0xf93015 => some .g1
      | 0xf93025 => some .g2
      | 0xf93031 => some .literal
      | _ => none

def interval (o : Op) : Nat × Nat :=
  match o with
  | .null => (0x6d0000,65536)
  | .nan => (0x83ff00,256)
  | .c7 => (0xed4700,256)
  | .save => (0xeda700,256)
  | .alt => (0xedb700,256)
  | .both => (0xedc700,256)
  | .same => (0xedfb00,256)
  | .g1 => (0xf93015,1)
  | .g2 => (0xf93025,1)
  | .literal => (0xf93031,1)

def width : Op → Nat
  | .null => 8
  | .g1 | .g2 | .literal => 24
  | _ => 16

def since : Op → Nat
  | .g1 | .g2 | .literal => 4
  | _ => 0

-- A full 24-bit window includes arbitrary bits after shorter opcodes.
theorem decode (version : Nat) (active : 4 ≤ version) (o : Op) (n : Nat) (small : n < (interval o).2) :
    Machine.decode true (since o) version (width o) 24 = (10 + width o,true) ∧
    read ((interval o).1 + n) = some o := by
  constructor
  · cases o <;> simp [Machine.decode,since,width,active]
  cases o <;> simp [interval] at small ⊢
  · simp [read, show (0x6d0000 + n) / 65536 = 0x6d by omega]
  · simp [read, show (0x83ff00 + n) / 65536 ≠ 0x6d by omega, show (0x83ff00 + n) / 256 = 0x83ff by omega]
  · simp [read, show (0xed4700 + n) / 65536 ≠ 0x6d by omega, show (0xed4700 + n) / 256 = 0xed47 by omega]
  · simp [read, show (0xeda700 + n) / 65536 ≠ 0x6d by omega, show (0xeda700 + n) / 256 = 0xeda7 by omega]
  · simp [read, show (0xedb700 + n) / 65536 ≠ 0x6d by omega, show (0xedb700 + n) / 256 = 0xedb7 by omega]
  · simp [read, show (0xedc700 + n) / 65536 ≠ 0x6d by omega, show (0xedc700 + n) / 256 = 0xedc7 by omega]
  · simp [read, show (0xedfb00 + n) / 65536 ≠ 0x6d by omega, show (0xedfb00 + n) / 256 = 0xedfb by omega]
  all_goals
    have h : n = 0 := by omega
    subst n
    rfl

-- Occupied slots keep their first value. Unoccupied slots capture the live value.
#guard keep (some 3) 5 == some 3
#guard keep none 5 == some 5
#guard jump false 0 1 == 2 && jump true 0 1 == 0
#guard commit 512 512 513 == 8 && commit 512 512 512 == 0
#guard bill 153 104 2 == -14 && bill 154 104 2 == 2
#guard read 0xeda7ff == some .save && read 0xedb700 == some .alt

end PaidEffects
#print axioms PaidEffects.total
#print axioms PaidEffects.chain
#print axioms PaidEffects.underflow
#print axioms PaidEffects.depthLimit
#print axioms PaidEffects.exceptionBudget
#print axioms PaidEffects.decode
