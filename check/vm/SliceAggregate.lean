namespace SliceAggregate

-- F93001. The count must be positive and fit the remaining stack.
-- The external call is opaque. Observations project the saved state to a flag.

inductive Op where
  | aggregate | two | zero | one | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .aggregate => [249,48,1]
  | .two => [114]
  | .zero => [112]
  | .one => [113]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::48::1::xs => some (.aggregate,xs)
  | 114::xs => some (.two,xs)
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

inductive V where
  | slice (bits : Bits)
  | word (n : Int)

abbrev S := List V

abbrev API := List Bits → Except Nat Bits

def readCount : S → Except Nat (Nat × S)
  | [] => .error 2
  | .slice _::_ => .error 7
  | .word n::xs => if 0 < n ∧ n.toNat ≤ xs.length then .ok (n.toNat,xs) else .error 5

def gather : Nat → S → List Bits → Except Nat (List Bits × S)
  | 0,xs,acc => .ok (acc,xs)
  | _+1,[],_ => .error 2
  | _+1,.word _::_,_ => .error 7
  | n+1,.slice x::xs,acc =>
    if x.length < 768 then .error 9 else gather n xs (x.take 768::acc)

def charge (n : Nat) := 4350*n-2650

def invoke (api : API) (x : List Bits) (xs : S) : Except Nat S :=
  match api x with
  | .ok b => .ok (.slice b::xs)
  | .error c => .error c

def act (api : API) : Op → S → Except Nat S
  | .aggregate,xs => do
    let (n,ys) ← readCount xs
    let (args,zs) ← gather n ys []
    invoke api args zs
  | .one,xs => .ok (.word 1::xs)
  | .zero,xs => .ok (.word 0::xs)
  | .two,xs => .ok (.word 2::xs)
  | .save,xs => .ok xs
  | .drop,[] => .error 2
  | .drop,_::xs => .ok xs

def base (a : Op) := 10+8*(encode a).length

def surcharge : Except Nat (Nat × S) → Nat
  | .ok (n,_) => charge n
  | .error _ => 0

def actual (a : Op) (xs : S) := base a + if a = .aggregate then surcharge (readCount xs) else 0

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

theorem fail (api : API) (g n t c : Nat) (b : Bool) (a : Op) (ops : List Op) (xs : S)
    (h : act api a xs = .error c) :
    run api g n t b xs (a::ops) =
      if g < n+base a then out (n+base a) t b
      else if g < n+actual a xs then out (n+actual a xs) t b
      else if g < n+actual a xs+50 then out (n+actual a xs+50) (t+1) b
      else (c,n+actual a xs+50,t+2,b,[.word 0]) := by rw [run,h]

theorem reject (api : API) (xs : S) (c : Nat) (h : readCount xs = .error c) :
    act api .aggregate xs = .error c ∧ actual .aggregate xs = 34 := by
  constructor
  · rw [act,h];rfl
  · simp [actual,h,base,encode,surcharge]

theorem range (n : Int) (xs : S) (bad : n ≤ 0 ∨ xs.length < n.toNat) :
    readCount (.word n::xs) = .error 5 := by rw [readCount,ite_eq_right (by omega)]

theorem admit (n : Nat) (xs : S) (p : 0 < n) (h : n ≤ xs.length) :
    readCount (.word n::xs) = .ok (n,xs) := by simp [readCount,p,h]

theorem meter (n : Nat) (xs : S) (p : 0 < n) (h : n ≤ xs.length) :
    actual .aggregate (.word n::xs) = 34+charge n := by simp [actual,admit n xs p h,base,encode,surcharge]

theorem extra (n : Nat) (p : 0 < n) : charge (n+1) = charge n+4350 := by unfold charge;omega

theorem consume (args : List Bits) (xs : S) (acc : List Bits)
    (h : ∀ x ∈ args, 768 ≤ x.length) :
    gather args.length (args.map V.slice ++ xs) acc =
      .ok ((args.map (List.take 768)).reverse ++ acc,xs) := by
  induction args generalizing acc with
  | nil => rfl
  | cons x args ih =>
    simp only [List.forall_mem_cons] at h
    simp [gather,show ¬ x.length < 768 by omega,ih _ h.2]

def stack (args : List Bits) (xs : S) : S := .word args.length::(args.map V.slice ++ xs)

theorem ready (api : API) (args : List Bits) (xs : S)
    (h : ∀ x ∈ args, 768 ≤ x.length) (p : 0 < args.length) :
    act api .aggregate (stack args xs) = invoke api (args.map (List.take 768)).reverse xs := by
  have k := consume args xs [] h
  rw [List.append_nil] at k
  rw [stack,act,admit _ _ p (by simp)]
  simp only [Except.bind,Bind.bind,k]

theorem late (api : API) (n : Nat) (xs : S) (p : 0 < n) (h : n ≤ xs.length)
    (c : Nat) (k : gather n xs [] = .error c) :
    act api .aggregate (.word n::xs) = .error c ∧
    actual .aggregate (.word n::xs) = 34+charge n := by
  refine ⟨?_,meter n xs p h⟩
  rw [act,admit n xs p h];simp only [Except.bind,Bind.bind,k]

theorem badAfter (args : List Bits) (xs : S) (acc : List Bits) (n c : Nat) (v : V)
    (h : ∀ x ∈ args, 768 ≤ x.length)
    (k : ∀ a, gather (n+1) (v::xs) a = .error c) :
    gather (args.length+(n+1)) (args.map V.slice ++ v::xs) acc = .error c := by
  induction args generalizing acc with
  | nil => simp [k]
  | cons x args ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.length_cons,Nat.succ_add,List.map_cons,List.cons_append,gather,ite_eq_right (by omega)]
    exact ih _ h.2

theorem agree (cpp rust : API) (same : ∀ args, cpp args.reverse = rust args)
    (args : List Bits) (xs : S) (h : ∀ x ∈ args, 768 ≤ x.length) (p : 0 < args.length) :
    act cpp .aggregate (stack args xs) = invoke rust (args.map (List.take 768)) xs := by
  rw [ready _ _ _ h p,invoke,same];rfl

theorem transfer (api : API) (args : List Bits) (xs : S) (g n t : Nat) (b : Bool) (tail : List Op)
    (h : ∀ x ∈ args, 768 ≤ x.length) (p : 0 < args.length) (z : Bits)
    (res : api (args.map (List.take 768)).reverse = .ok z)
    (paid : n+(34+charge args.length) ≤ g) :
    run api g n t b (stack args xs) (.aggregate::tail) =
      run api g (n+(34+charge args.length)) (t+1) b (.slice z::xs) tail := by
  have k : actual .aggregate (stack args xs) = 34+charge args.length :=
    meter _ _ p (by simp)
  rw [run,show base .aggregate = 34 by rfl,k,ite_eq_right (by omega),ite_eq_right (by omega),
    ready _ _ _ h p,invoke,res]
  cases b <;> rfl

theorem oneCost : charge 1 = 1700 := by decide

theorem invalid (api : API) (n t g : Nat) (b : Bool) (xs : S) (v : Int) (tail : List Op)
    (bad : v ≤ 0 ∨ xs.length < v.toNat) (ok : n+84 ≤ g) :
    run api g n t b (.word v::xs) (.aggregate::tail) = (5,n+84,t+2,b,[.word 0]) := by
  obtain ⟨a,m⟩ := reject api _ _ (range v xs bad)
  rw [fail _ _ _ _ _ _ _ _ _ a,show base .aggregate = 34 by rfl,m]
  simp [show ¬g<n+34 by omega,show ¬g<n+84 by omega,Nat.add_assoc]

#guard charge 1 == 1700
#guard charge 2 == 6050
#guard actual .aggregate [.word 0] == 34

end SliceAggregate

#print axioms SliceAggregate.direct
#print axioms SliceAggregate.whole
#print axioms SliceAggregate.wire
#print axioms SliceAggregate.fail
#print axioms SliceAggregate.reject
#print axioms SliceAggregate.range
#print axioms SliceAggregate.admit
#print axioms SliceAggregate.meter
#print axioms SliceAggregate.extra
#print axioms SliceAggregate.consume
#print axioms SliceAggregate.ready
#print axioms SliceAggregate.late
#print axioms SliceAggregate.badAfter
#print axioms SliceAggregate.agree
#print axioms SliceAggregate.transfer
#print axioms SliceAggregate.oneCost
#print axioms SliceAggregate.invalid
