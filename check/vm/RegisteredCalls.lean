namespace RegisteredCalls

-- F910, F911, F914 and F915. Stack heads are the top values.
-- The external Boolean result is supplied after argument preparation.
-- The registration counter only tracks F910 and F911.

inductive Op where
  | edWord | edSlice | pWord | pSlice | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .edWord => [249,16]
  | .edSlice => [249,17]
  | .pWord => [249,20]
  | .pSlice => [249,21]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::16::xs => some (.edWord,xs)
  | 249::17::xs => some (.edSlice,xs)
  | 249::20::xs => some (.pWord,xs)
  | 249::21::xs => some (.pSlice,xs)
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

inductive V where
  | word (n : Int)
  | slice (b : Bits)
  | other
  deriving BEq

abbrev S := List V

abbrev Args := V × Bits × V

abbrev API := Op → Args → Bool

def ed (a : Op) := a == .edWord || a == .edSlice

def p (a : Op) := a == .pWord || a == .pSlice

def call (a : Op) := ed a || p a

def keyed (a : Op) : V → Bool
  | .word _ => ed a
  | .slice _ => p a
  | .other => false

def fits (x : Int) := decide (0 ≤ x ∧ x < 2^256)

def msgError (a : Op) : V → Nat
  | .word x => if a == .edWord || a == .pWord then if fits x then 0 else 5 else 7
  | .slice b => if a == .edSlice || a == .pSlice then if b.length % 8 = 0 then 0 else 9 else 7
  | .other => 7

def prep (a : Op) : S → Except Nat (Args × S)
  | k::s::m::xs =>
    if !keyed a k then .error 7 else
    match s with
    | .slice sig =>
      if msgError a m ≠ 0 then .error (msgError a m) else
      if sig.length < 512 then .error 9 else
      match k with
      | .word x => if fits x then .ok ((m,sig.take 512,k),xs) else .error 5
      | .slice b => if b.length < 264 then .error 9 else .ok ((m,sig.take 512,.slice (b.take 264)),xs)
      | .other => .error 7
    | _ => .error 7
  | _ => .error 2

def flag (b : Bool) : V := .word (if b then -1 else 0)

def act (api : API) (a : Op) (xs : S) : Except Nat S :=
  if call a then
    match prep a xs with
    | .error c => .error c
    | .ok (args,t) => .ok (flag (api a args)::t)
  else if a == .save then .ok xs else
    match xs with
    | [] => .error 2
    | _::tail => .ok tail

def base (a : Op) := 10+8*(encode a).length

def extra (a : Op) (k : Nat) := if ed a then (if k < 10 then 0 else 4000) else if p a then 3500 else 0

def next (a : Op) (k : Nat) := k + (if ed a then 1 else 0)

def actual (a : Op) (k : Nat) (xs : S) := base a + match prep a xs with
  | .ok _ => extra a k
  | .error _ => 0

abbrev Bill := Int × Nat × Nat × Bool × S

def out (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])

def run (api : API) (g : Nat) : Nat → Nat → Nat → Bool → S → List Op → Bill
  | _,n,t,b,xs,[] => if g < n+5 then out (n+5) t b else (0,n+5,t+1,true,xs)
  | k,n,t,b,xs,a::ops =>
    if g < n+base a then out (n+base a) t b else
    if g < n+actual a k xs then out (n+actual a k xs) t b else
    match act api a xs with
    | .error c => if g < n+actual a k xs+50 then out (n+actual a k xs+50) (t+1) b
                  else (c,n+actual a k xs+50,t+2,b,[.word 0])
    | .ok ys =>
      run api g (next a k) (n+actual a k xs) (t+1) (b || a == .save) ys ops

theorem fail (api : API) (g k n t c : Nat) (b : Bool) (a : Op) (ops : List Op) (xs : S)
    (h : act api a xs = .error c) :
    run api g k n t b xs (a::ops) =
      if g < n+base a then out (n+base a) t b
      else if g < n+actual a k xs then out (n+actual a k xs) t b
      else if g < n+actual a k xs+50 then out (n+actual a k xs+50) (t+1) b
      else (c,n+actual a k xs+50,t+2,b,[.word 0]) := by rw [run,h]

theorem short (a : Op) (xs : S) (h : xs.length < 3) : prep a xs = .error 2 := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | _::_::_::_ => simp at h; omega

theorem wrong (a : Op) (key m v : V) (xs : S) (h : keyed a key = false) :
    prep a (key::v::m::xs) = .error 7 := by simp [prep,h]

theorem message (a : Op) (key m : V) (sig : Bits) (xs : S)
    (h : keyed a key = true) (e : msgError a m ≠ 0) :
    prep a (key::.slice sig::m::xs) = .error (msgError a m) := by simp [prep,h,e]

theorem truncated (a : Op) (key m : V) (sig : Bits) (xs : S)
    (h : keyed a key = true) (e : msgError a m = 0) (s : sig.length < 512) :
    prep a (key::.slice sig::m::xs) = .error 9 := by simp [prep,h,e,s]

theorem intKey (a : Op) (x : Int) (m : V) (sig : Bits) (xs : S)
    (h : ed a = true) (e : msgError a m = 0) (s : 512 ≤ sig.length) :
    prep a (.word x::.slice sig::m::xs) =
    if fits x then .ok ((m,sig.take 512,.word x),xs) else .error 5 := by
  simp [prep,keyed,h,e,Nat.not_lt.mpr s]

theorem sliceKey (a : Op) (x : Bits) (m : V) (sig : Bits) (xs : S)
    (h : p a = true) (e : msgError a m = 0) (s : 512 ≤ sig.length) :
    prep a (.slice x::.slice sig::m::xs) =
    if x.length < 264 then .error 9 else .ok ((m,sig.take 512,.slice (x.take 264)),xs) := by
  simp [prep,keyed,h,e,Nat.not_lt.mpr s]

theorem reject (api : API) (a : Op) (xs : S) (k c : Nat)
    (ha : call a = true) (h : prep a xs = .error c) :
    act api a xs = .error c ∧ actual a k xs = base a := by simp [act,ha,h,actual]

theorem transfer (api : API) (g k n t : Nat) (b : Bool) (a : Op) (ops : List Op)
    (xs ys : S) (u : Args) (ha : call a = true) (h : prep a xs = .ok (u,ys))
    (paid : n+(base a+extra a k) ≤ g) :
    run api g k n t b xs (a::ops) =
    run api g (next a k) (n+(base a+extra a k)) (t+1) b
      (.word (if api a u then -1 else 0)::ys) ops := by
  have no : (a == .save) = false := by cases a <;> first | rfl | contradiction
  rw [run]
  simp [act,actual,h,ha,flag,no,show ¬g < n + base a by omega,Nat.not_lt.mpr paid]

def price : Nat → List Op → Nat
  | _,[] => 0
  | k,a::ops => extra a k + price (next a k) ops

theorem total (k : Nat) (ops : List Op) :
    price k ops = 4000*((k+(ops.filter ed).length-10)-(k-10))+3500*(ops.filter p).length := by
  induction ops generalizing k with
  | nil => simp [price]
  | cons a ops ih =>
    rw [price,ih]
    simp only [next,extra,List.filter_cons]
    cases a <;> simp [ed,p] <;> (try split) <;> omega

theorem admitted (api : API) (a : Op) (k : Nat) (xs ys : S) (h : act api a xs = .ok ys) :
    actual a k xs = base a + extra a k := by
  unfold actual
  cases e : prep a xs with
  | ok => rfl
  | error c =>
    by_cases hc : call a = true
    · simp [act,hc,e] at h
    · cases a <;> first | rfl | contradiction

def execute (api : API) : S → List Op → Option S
  | xs,[] => some xs
  | xs,a::ops =>
    match act api a xs with
    | .error _ => none
    | .ok z => execute api z ops

theorem finish (api : API) (g k n t : Nat) (b : Bool) (xs ys : S) (ops : List Op)
    (ok : execute api xs ops = some ys)
    (paid : n+(ops.map base).sum+price k ops+5 ≤ g) :
    run api g k n t b xs ops = (0,n+(ops.map base).sum+price k ops+5,t+ops.length+1,true,ys) := by
  induction ops generalizing xs k n t b with
  | nil =>
    simp [execute] at ok
    simp [price] at paid
    simp [run,price,ok,Nat.not_lt.mpr paid]
  | cons a ops ih =>
    rw [execute] at ok
    cases h : act api a xs with
    | error c => simp [h] at ok
    | ok zs =>
      simp only [h] at ok
      simp only [List.map_cons,List.sum_cons,price,List.length_cons] at paid ⊢
      rw [run,admitted api a k xs zs h, ite_eq_right (by omega), ite_eq_right (by omega),h]
      have recd := ih (next a k) (n+(base a+extra a k)) (t+1) (b || a == .save) zs ok (by omega)
      simp only [recd]
      simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

#guard extra .edWord 9 == 0 && extra .edSlice 10 == 4000
#guard extra .pWord 0 == 3500 && extra .pSlice 20 == 3500
#guard (run (fun _ _ => false) 76 11 0 0 false [.word 0,.slice [],.word (-1)] [.edWord]).1 == 5
#guard (run (fun _ _ => false) 76 11 0 0 false [.word (-1),.slice [],.word 0] [.edWord]).1 == 9

end RegisteredCalls

#print axioms RegisteredCalls.direct
#print axioms RegisteredCalls.whole
#print axioms RegisteredCalls.wire
#print axioms RegisteredCalls.fail
#print axioms RegisteredCalls.short
#print axioms RegisteredCalls.wrong
#print axioms RegisteredCalls.message
#print axioms RegisteredCalls.truncated
#print axioms RegisteredCalls.intKey
#print axioms RegisteredCalls.sliceKey
#print axioms RegisteredCalls.reject
#print axioms RegisteredCalls.transfer
#print axioms RegisteredCalls.total
#print axioms RegisteredCalls.admitted
#print axioms RegisteredCalls.finish
