namespace SliceWords

-- The integer is on top and the slice is immediately below it. A
-- successful chain passes the actual output slice to the next call.
-- Linked records the width and the external reply at each step.

inductive Op where
  | first | second | zero | one | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .first => [249,48,19]
  | .second => [249,48,35]
  | .zero => [112]
  | .one => [113]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::48::19::xs => some (.first,xs)
  | 249::48::35::xs => some (.second,xs)
  | 112::xs => some (.zero,xs)
  | 113::xs => some (.one,xs)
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

inductive V where
  | slice (bits : Bits)
  | word (n : Int)

abbrev S := List V

abbrev API := Bool → Bits → Int → Except Nat Bits

def op (i : Bool) : Op := if i then .second else .first

def push (j : Bool) : Op := if j then .one else .zero

def arg (j : Bool) : Int := if j then 1 else 0

def invoke (api : API) (i : Bool) (x : Bits) (v : Int) (xs : S) : Except Nat S :=
  match api i x v with
  | .ok y => .ok (.slice y::xs)
  | .error c => .error c

def call (api : API) (i : Bool) : S → Except Nat S
  | .word v::.slice x::xs =>
    if x.length < width i then .error 9 else invoke api i (x.take (width i)) v xs
  | _::_::_ => .error 7
  | _ => .error 2

def act (api : API) : Op → S → Except Nat S
  | .first,xs => call api false xs
  | .second,xs => call api true xs
  | .one,xs => .ok (.word 1::xs)
  | .zero,xs => .ok (.word 0::xs)
  | .save,xs => .ok xs
  | .drop,[] => .error 2
  | .drop,_::xs => .ok xs

def binary (a : Op) := a == .first || a == .second

def base (a : Op) := 10+8*(encode a).length

def fee (a : Op) := base a + match a with
  | .first => 5200
  | .second => 10550
  | _ => 0

def actual (a : Op) (xs : S) := if binary a && xs.length < 2 then base a else fee a

theorem full (api : API) (a : Op) (xs ys : S) (r : act api a xs = .ok ys) :
    actual a xs = fee a := by
  unfold actual
  split
  next h =>
    simp at h
    rcases h with ⟨h,k⟩
    match xs with
    | [] | [_] => cases a <;> first | solve | simp [binary] at h | simp [act,call] at r
    | _::_::_ => simp at k;omega
  rfl

abbrev Bill := Int × Nat × Nat × Bool × S

def out (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])

def run (api : API) (g : Nat) : Nat → Nat → Bool → S → List Op → Bill
  | n,t,b,xs,[] => if g < n+5 then out (n+5) t b else (0,n+5,t+1,true,xs)
  | n,t,b,xs,a::ops =>
    if g < n+base a then out (n+base a) t b else
    if g < n+actual a xs then out (n+actual a xs) t b else
    match act api a xs with
    | .error c => if g < n+actual a xs+50 then out (n+actual a xs+50) (t+1) b
                  else (c,n+actual a xs+50,t+2,b,[.word 0])
    | .ok ys =>
      run api g (n+actual a xs) (t+1) (b || a == .save) ys ops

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
      have cost := full api a xs us r
      rw [show total (a::ops) = fee a+total ops by rfl] at ok ⊢
      rw [List.cons_append,run,cost,ite_eq_right (by have := ge a;omega),r]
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
      have cost := full api a xs us r
      rw [show total (a::ops) = fee a+total ops by rfl] at low
      rw [List.cons_append,run,cost]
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
      else if g < n+actual a xs then out (n+actual a xs) t b
      else if g < n+actual a xs+50 then out (n+actual a xs+50) (t+1) b
      else (c,n+actual a xs+50,t+2,b,[.word 0]) := by rw [run,h]

theorem selected (api : API) (i : Bool) (xs : S) : act api (op i) xs = call api i xs := by cases i <;> rfl

theorem price (i : Bool) : base (op i) = 34 ∧ fee (op i) = if i then 10584 else 5234 := by
  cases i <;> decide

theorem missing (api : API) (i : Bool) (xs : S) (h : xs.length < 2) :
    act api (op i) xs = .error 2 ∧ actual (op i) xs = 34 := by
  match xs with
  | [] => cases i <;> exact ⟨rfl,rfl⟩
  | [v] => cases i <;> cases v <;> exact ⟨rfl,rfl⟩
  | _::_::_ => simp at h;omega

theorem charged (i : Bool) (x y : V) (xs : S) : actual (op i) (x::y::xs) = fee (op i) := by
  unfold actual; apply ite_eq_right; simp

theorem wrong (api : API) (i : Bool) (x : Bits) (v w : Int) (y : V) (xs : S) :
    act api (op i) (.slice x::y::xs) = .error 7 ∧
    act api (op i) (.word v::.word w::xs) = .error 7 := by rw [selected,selected];exact ⟨rfl,rfl⟩

theorem short (api : API) (i : Bool) (x : Bits) (v : Int) (xs : S) (h : x.length < width i) :
    act api (op i) (.word v::.slice x::xs) = .error 9 := by rw [selected,call,ite_eq_left h]

theorem takeInput (api : API) (i : Bool) (x more : Bits) (v : Int) (xs : S) (h : x.length = width i) :
    act api (op i) (.word v::.slice (x++more)::xs) = invoke api i x v xs := by
  rw [selected,call,←h];simp;intro h;omega

def chain (i : Bool) (js : List Bool) := js.flatMap fun j => [push j,op i]

inductive Linked (api : API) (i : Bool) : Bits → List Bool → Bits → Prop where
  | nil (x) : Linked api i x [] x
  | cons {x y z j js} : x.length = width i → api i x (arg j) = .ok y →
      Linked api i y js z → Linked api i x (j::js) z

theorem linked (api : API) (i : Bool) (xs : S) (x z : Bits) (js : List Bool)
    (h : Linked api i x js z) : follow api (.slice x::xs) (chain i js) = some (.slice z::xs) := by
  induction h with
  | nil => rfl
  | @cons x y z j js hx p _ ih =>
    have k := takeInput api i x [] (arg j) xs hx
    simp [invoke,p] at k
    change follow api _ (push j::op i::chain i js) = _
    rw [follow,show act api (push j) (.slice x::xs) = .ok (.word (arg j)::.slice x::xs) by cases j <;> rfl]
    simp only [follow,k];exact ih

theorem amount (i : Bool) (js : List Bool) :
    total (chain i js) = js.length * (18 + fee (op i)) := by
  induction js with
  | nil => simp [total,chain]
  | cons j js ih =>
    change fee (push j)+(fee (op i)+total (chain i js)) = _
    rw [ih,List.length_cons,Nat.succ_mul,show fee (push j) = 18 by cases j <;> rfl];omega

theorem cutoff (g n t : Nat) (b i : Bool) (api : API) (xs : S) (x z : Bits) (js : List Bool)
    (h : Linked api i x js z) (start : n ≤ g) :
    (run api g n t b (.slice x::xs) (chain i js)).1 = 0 ↔
      n + js.length * (18 + fee (op i)) + 5 ≤ g := by
  rw [threshold _ _ _ _ _ _ _ _ (linked api i xs x z js h) start, amount]

#guard actual .first [.word 0] == 34
#guard actual .first [.word 0,.slice []] == 5234
#guard fee .second == 10584

end SliceWords

#print axioms SliceWords.direct
#print axioms SliceWords.whole
#print axioms SliceWords.wire
#print axioms SliceWords.full
#print axioms SliceWords.ge
#print axioms SliceWords.success
#print axioms SliceWords.partialRun
#print axioms SliceWords.threshold
#print axioms SliceWords.fail
#print axioms SliceWords.selected
#print axioms SliceWords.price
#print axioms SliceWords.missing
#print axioms SliceWords.charged
#print axioms SliceWords.wrong
#print axioms SliceWords.short
#print axioms SliceWords.takeInput
#print axioms SliceWords.linked
#print axioms SliceWords.amount
#print axioms SliceWords.cutoff
