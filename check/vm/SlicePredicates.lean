namespace SlicePredicates

-- The interface supplies a zero slice and membership answers for each
-- width. Stack head is top. A predicate reads just the required prefix.
-- Theorems using Sized assume only the advertised lengths of zero slices.

inductive Op where
  | zero1 | zero2 | check1 | check2 | test1 | test2 | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .zero1 => [249, 48, 21]
  | .zero2 => [249, 48, 37]
  | .check1 => [249, 48, 23]
  | .check2 => [249, 48, 39]
  | .test1 => [249, 48, 24]
  | .test2 => [249, 48, 40]
  | .drop => [48]
  | .save => [248, 15]

def read : List Nat → Option (Op × List Nat)
  | 249::48::21::xs => some (.zero1,xs)
  | 249::48::37::xs => some (.zero2,xs)
  | 249::48::23::xs => some (.check1,xs)
  | 249::48::39::xs => some (.check2,xs)
  | 249::48::24::xs => some (.test1,xs)
  | 249::48::40::xs => some (.test2,xs)
  | 48::xs => some (.drop,xs)
  | 248::15::xs => some (.save,xs)
  | _ => none

def decode : Nat → List Nat → Option (List Op)
  | _,[] => some []
  | 0,_::_ => none
  | k+1,bs => do
    let (a,tail) ← read bs
    return a::(← decode k tail)

def pack (code : List Nat) :=
  [181,238,156,114,1,1,1,1,0,code.length+2,0,0,2*code.length] ++ code

def packet : List Nat → Option (List Op)
  | 181::238::156::114::1::1::1::1::0::n::0::0::d::bs =>
      if n=bs.length+2 ∧ d=2*bs.length ∧ bs.length ≤ 127 then decode bs.length bs else none
  | _ => none

theorem direct (a : Op) (bs : List Nat) : read (encode a ++ bs) = some (a,bs) := by cases a <;> rfl

theorem whole (ops : List Op) (k : Nat) (ok : (ops.flatMap encode).length ≤ k) :
    decode k (ops.flatMap encode) = some ops := by
  induction ops generalizing k with
  | nil => cases k <;> rfl
  | cons a ops ih =>
    have pos : 0 < (encode a).length := by cases a <;> decide
    simp only [List.flatMap_cons,List.length_append] at ok
    cases k with
    | zero => omega
    | succ k =>
      specialize ih k (by omega)
      cases a <;> simp [encode,decode,read,ih]

theorem wire (ops : List Op) (ok : (ops.flatMap encode).length ≤ 127) :
    packet (pack (ops.flatMap encode)) = some ops := by
  simp [pack,packet,-List.length_flatMap,ok,whole ops _ (Nat.le_refl _)]

abbrev Bits := List Bool

def width (big : Bool) := if big then 768 else 384

structure API where
  zero : Bool → Bits
  member : Bool → Bits → Bool

inductive V where
  | slice (bits : Bits)
  | word (n : Int)

abbrev S := List V

def test (big group : Bool) : Op :=
  if group then (if big then .check2 else .check1) else (if big then .test2 else .test1)

def push (big : Bool) : Op := if big then .zero2 else .zero1

def answer (api : API) (big group : Bool) (x : Bits) : Int :=
  if (if group then api.member big x else decide (x = api.zero big)) then -1 else 0

def inspect (api : API) (big group : Bool) : S → Except Nat S
  | [] => .error 2
  | .word _::_ => .error 7
  | .slice x::xs => if x.length < width big then .error 9
      else .ok (.word (answer api big group (x.take (width big)))::xs)

def act (api : API) : Op → S → Except Nat S
  | .zero1,xs => .ok (.slice (api.zero false)::xs)
  | .zero2,xs => .ok (.slice (api.zero true)::xs)
  | .test1,xs => inspect api false false xs
  | .test2,xs => inspect api true false xs
  | .check1,xs => inspect api false true xs
  | .check2,xs => inspect api true true xs
  | .save,xs => .ok xs
  | .drop,[] => .error 2
  | .drop,_::xs => .ok xs

def base (a : Op) := 10+8*(encode a).length

def fee (a : Op) := base a + match a with
  | .check1 => 2950
  | .check2 => 4250
  | _ => 0

abbrev Bill := Int × Nat × Nat × Bool × S

def out (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])

def run (api : API) (g : Nat) : Nat → Nat → Bool → S → List Op → Bill
  | n,t,b,xs,[] => if g < n+5 then out (n+5) t b else (0,n+5,t+1,true,xs)
  | n,t,b,xs,a::ops =>
    if g < n+base a then out (n+base a) t b else
    if g < n+fee a then out (n+fee a) t b else
    match act api a xs with
    | .error c => if g < n+fee a+50 then out (n+fee a+50) (t+1) b
                  else (c,n+fee a+50,t+2,b,[.word 0])
    | .ok ys =>
      run api g (n+fee a) (t+1) (b || a == .save) ys ops

def follow (api : API) : S → List Op → Option S
  | xs,[] => some xs
  | xs,a::ops => match act api a xs with
    | .error _ => none
    | .ok ys => follow api ys ops

def total (ops : List Op) := (ops.map fee).sum

def saved (b : Bool) (ops : List Op) := b || ops.contains .save

theorem ge (a : Op) : base a ≤ fee a := Nat.le_add_right _ _

theorem success (api : API) (g n t : Nat) (b : Bool) (ops tail : List Op) (xs ys : S)
    (h : follow api xs ops = some ys) (ok : n+total ops ≤ g) :
    run api g n t b xs (ops++tail) =
    run api g (n+total ops) (t+ops.length) (saved b ops) ys tail := by
  induction ops generalizing xs n t b with
  | nil => simp [follow] at h; simp [h,total,saved]
  | cons a ops ih =>
    rw [follow] at h
    split at h
    · contradiction
    next us r =>
      rw [show total (a::ops) = fee a+total ops by rfl] at ok ⊢
      rw [List.cons_append,run,ite_eq_right (by have := ge a;omega),r]
      simp only [show ¬g < n+fee a by omega,↓reduceIte]
      rw [ih _ _ _ us h (by omega)]
      simp [saved,Nat.add_assoc,Bool.or_assoc]
      all_goals rw [Nat.add_comm 1];cases a <;> rfl

theorem partialRun (api : API) (g n t : Nat) (b : Bool) (ops tail : List Op) (xs ys : S)
    (h : follow api xs ops = some ys) (low : g < n+total ops) (start : n ≤ g) :
    ∃ k u, g < u ∧ (run api g n t b xs (ops++tail)).1 = -14 ∧
       (run api g n t b xs (ops++tail)).2.1 = u ∧
       (run api g n t b xs (ops++tail)).2.2.1 = k+2 := by
  induction ops generalizing xs n t b with
  | nil => simp [total] at low;omega
  | cons a ops ih =>
    rw [follow] at h
    split at h
    · contradiction
    next us r =>
      rw [show total (a::ops) = fee a+total ops by rfl] at low
      rw [List.cons_append,run]
      split
      next high => exact ⟨_,_,high,rfl,rfl,rfl⟩
      split
      next high => exact ⟨_,_,high,rfl,rfl,rfl⟩
      rw [r]
      exact ih _ _ _ us h (by omega) (by omega)

theorem threshold (api : API) (g n t : Nat) (b : Bool) (ops : List Op) (xs ys : S)
    (h : follow api xs ops = some ys) (start : n ≤ g) :
    (run api g n t b xs ops).1 = 0 ↔ n+total ops+5 ≤ g := by
  by_cases ok : n+total ops ≤ g
  · have eq := success api g n t b ops [] xs ys h ok
    rw [List.append_nil] at eq
    rw [eq,run];split <;> simp [out] <;> omega
  · obtain ⟨_,_,_,r,_⟩ := partialRun api g n t b ops [] xs ys h (by omega) start
    rw [List.append_nil] at r
    rw [r];omega

theorem fail (api : API) (g n t c : Nat) (b : Bool) (a : Op) (ops : List Op) (xs : S)
    (h : act api a xs = .error c) :
    run api g n t b xs (a::ops) =
      if g < n+base a then out (n+base a) t b
      else if g < n+fee a then out (n+fee a) t b
      else if g < n+fee a+50 then out (n+fee a+50) (t+1) b
      else (c,n+fee a+50,t+2,b,[.word 0]) := by rw [run,h]

theorem dispatch (api : API) (i j : Bool) (xs : S) :
    act api (test i j) xs = inspect api i j xs := by cases i <;> cases j <;> rfl

theorem bill (i j : Bool) : base (test i j) = 34 ∧
    fee (test i j) = (if j then (if i then 4284 else 2984) else 34) := by
  cases i <;> cases j <;> decide

theorem takeInput (api : API) (i j : Bool) (x more : Bits) (xs : S) (h : x.length = width i) :
    act api (test i j) (.slice (x++more)::xs) = .ok (.word (answer api i j x)::xs) := by
  rw [dispatch,inspect,← h]; simp

theorem short (api : API) (i j : Bool) (x : Bits) (xs : S) (h : x.length < width i) :
    act api (test i j) (.slice x::xs) = .error 9 := by rw [dispatch,inspect,ite_eq_left h]

theorem wrong (api : API) (i j : Bool) (w : Int) (xs : S) :
    act api (test i j) [] = .error 2 ∧ act api (test i j) (.word w::xs) = .error 7 := by
  rw [dispatch,dispatch]; exact ⟨rfl,rfl⟩

theorem produce (api : API) (i : Bool) (xs : S) :
    act api (push i) xs = .ok (.slice (api.zero i)::xs) := by cases i <;> rfl

def Sized (api : API) := ∀ i, (api.zero i).length = width i

theorem pair (api : API) (size : Sized api) (i j : Bool) (xs : S) :
    follow api xs [push i,test i j] = some (.word (answer api i j (api.zero i))::xs) := by
  have h := takeInput api i j _ [] xs (size i)
  rw [List.append_nil] at h
  rw [follow,produce]; simp [follow,h]

theorem identity (api : API) (size : Sized api) (i : Bool) (xs : S) :
    follow api xs [push i,test i false] = some (.word (-1)::xs) := by
  rw [pair api size];simp [answer]

def blocks (calls : List (Bool × Bool)) := calls.flatMap fun a => [push a.1,test a.1 a.2,.drop]

theorem restore (api : API) (size : Sized api) (calls : List (Bool × Bool)) (xs : S) :
    follow api xs (blocks calls) = some xs := by
  induction calls with
  | nil => rfl
  | cons a calls ih =>
    have h := takeInput api a.1 a.2 _ [] xs (size a.1)
    rw [List.append_nil] at h
    change follow api xs (push a.1::test a.1 a.2::.drop::blocks calls) = _
    rw [follow,produce];simp only [follow,h];exact ih

theorem mixed (api : API) (size : Sized api) (calls : List (Bool × Bool)) (xs : S)
    (g n t : Nat) (b : Bool) (ops : List Op) (ok : n+total (blocks calls) ≤ g) :
    run api g n t b xs (blocks calls++ops) =
      run api g (n+total (blocks calls)) (t+(blocks calls).length) (saved b (blocks calls)) xs ops :=
  success _ _ _ _ _ _ _ _ _ (restore api size calls xs) ok

theorem propagated (api : API) (i j : Bool) (xs ys : S) (ops tail : List Op)
    (n g t c : Nat) (b : Bool) (p : follow api xs ops = some ys)
    (ok : n+total ops ≤ g) (err : act api (test i j) ys = .error c) :
    let u := n+total ops
    let k := t+ops.length
    let f := u + fee (test i j)
    let h := saved b ops
    run api g n t b xs (ops++test i j::tail) =
      if g < u+34 then out (u+34) k h
      else if g < f then out f k h
      else if g < f+50 then out (f+50) (k+1) h
      else (c,f+50,k+2,h,[.word 0]) := by
  dsimp only
  rw [success _ _ _ _ _ _ _ _ _ p ok,fail _ _ _ _ _ _ _ _ _ err,(bill i j).1]

theorem crossed (api : API) (size : Sized api) (j : Bool) (xs : S)
    (g t n : Nat) (b : Bool) (tail : List Op) (ok : n+34+fee (test true j)+50 ≤ g) :
    run api g n t b xs (.zero1::test true j::tail) =
      (9,n+34+fee (test true j)+50,t+3,b,[.word 0]) := by
  have h := short api true j (api.zero false) xs (by rw [size];decide)
  rw [run]
  simp only [show base .zero1 = 34 by rfl,show fee .zero1 = 34 by rfl,
    show ¬g < n+34 by omega,↓reduceIte,show act api .zero1 xs = .ok (.slice (api.zero false)::xs) by rfl]
  rw [fail _ _ _ _ _ _ _ _ _ h]
  have := ge (test true j)
  simp [show ¬g < n+34+base (test true j) by omega,show ¬g < n+34+fee (test true j) by omega,
    show ¬g < n+34+fee (test true j)+50 by omega]

#guard fee .check1 == 2984
#guard fee .test2 == 34
#guard width true == 768

end SlicePredicates

#print axioms SlicePredicates.direct
#print axioms SlicePredicates.whole
#print axioms SlicePredicates.wire
#print axioms SlicePredicates.ge
#print axioms SlicePredicates.success
#print axioms SlicePredicates.partialRun
#print axioms SlicePredicates.threshold
#print axioms SlicePredicates.fail
#print axioms SlicePredicates.dispatch
#print axioms SlicePredicates.bill
#print axioms SlicePredicates.takeInput
#print axioms SlicePredicates.short
#print axioms SlicePredicates.wrong
#print axioms SlicePredicates.produce
#print axioms SlicePredicates.pair
#print axioms SlicePredicates.identity
#print axioms SlicePredicates.restore
#print axioms SlicePredicates.mixed
#print axioms SlicePredicates.propagated
#print axioms SlicePredicates.crossed
