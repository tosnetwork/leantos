namespace SliceCalls

-- The first operand popped supplies the right argument. Binary calls
-- check depth before the body charge. Unary calls pay before inspecting
-- the stack. The interface supplies a returned slice or an error code.

inductive Op where
  | add1 | sub1 | neg1 | map1 | add2 | sub2 | neg2 | map2 | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .add1 => [249, 48, 16]
  | .sub1 => [249, 48, 17]
  | .neg1 => [249, 48, 18]
  | .map1 => [249, 48, 22]
  | .add2 => [249, 48, 32]
  | .sub2 => [249, 48, 33]
  | .neg2 => [249, 48, 34]
  | .map2 => [249, 48, 38]
  | .drop => [48]
  | .save => [248, 15]

def read : List Nat → Option (Op × List Nat)
  | 249::48::16::xs => some (.add1,xs)
  | 249::48::17::xs => some (.sub1,xs)
  | 249::48::18::xs => some (.neg1,xs)
  | 249::48::22::xs => some (.map1,xs)
  | 249::48::32::xs => some (.add2,xs)
  | 249::48::33::xs => some (.sub2,xs)
  | 249::48::34::xs => some (.neg2,xs)
  | 249::48::38::xs => some (.map2,xs)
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

abbrev API := Op → List Bits → Except Nat Bits

def bin (i sub : Bool) : Op :=
  if i then (if sub then .sub2 else .add2) else (if sub then .sub1 else .add1)

def one (i map : Bool) : Op :=
  if i then (if map then .map2 else .neg2) else (if map then .map1 else .neg1)

def binary : Op → Bool
  | .add1 | .add2 | .sub1 | .sub2 => true
  | _ => false

def big : Op → Bool
  | .add2 | .sub2 | .neg2 | .map2 => true
  | _ => false

def takeBits (w : Nat) : V → Except Nat Bits
  | .word _ => .error 7
  | .slice x => if x.length < w then .error 9 else .ok (x.take w)

def invoke (api : API) (a : Op) (args : List Bits) (xs : S) : Except Nat S :=
  match api a args with
  | .error c => .error c
  | .ok y => .ok (.slice y::xs)

def call (api : API) (a : Op) (w : Nat) : Bool → S → Except Nat S
  | false,x::xs => do
    let l ← takeBits w x
    invoke api a [l] xs
  | true,y::x::xs => do
    let r ← takeBits w y
    let l ← takeBits w x
    invoke api a [l,r] xs
  | _,_ => .error 2

def act (api : API) (a : Op) (xs : S) : Except Nat S :=
  if a = .save then .ok xs else if a = .drop then
    match xs with
    | [] => .error 2
    | _::ys => .ok ys
  else call api a (width (big a)) (binary a) xs

def base (a : Op) := 10+8*(encode a).length

def fee (a : Op) := base a + match a with
  | .add1 | .sub1 => 3900
  | .add2 | .sub2 => 6100
  | .neg1 => 750
  | .neg2 => 1550
  | .map1 => 2350
  | .map2 => 7950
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
    | [] | [_] => cases a <;> first | solve | simp [binary] at h | simp [act,call,binary] at r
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

theorem binaryCall (api : API) (i sub : Bool) (xs : S) :
    act api (bin i sub) xs = call api (bin i sub) (width i) true xs := by cases i <;> cases sub <;> rfl

theorem unaryCall (api : API) (i map : Bool) (xs : S) :
    act api (one i map) xs = call api (one i map) (width i) false xs := by cases i <;> cases map <;> rfl

theorem prices (i j : Bool) :
    fee (bin i j) = (if i then 6134 else 3934) ∧
    fee (one i j) = (if i then (if j then 7984 else 1584) else (if j then 2384 else 784)) := by
  cases i <;> cases j <;> decide

theorem early (api : API) (i j : Bool) (xs : S) (h : xs.length < 2) :
    act api (bin i j) xs = .error 2 ∧ actual (bin i j) xs = 34 := by
  constructor
  · rw [binaryCall]
    match xs with
    | [] | [_] => rfl
    | _::_::_ => simp at h;omega
  · simp [actual,h,show binary (bin i j) = true by cases i <;> cases j <;> rfl]
    cases i <;> cases j <;> rfl

theorem late (api : API) (i j : Bool) :
    act api (one i j) [] = .error 2 ∧ actual (one i j) [] = fee (one i j) := by
  cases i <;> cases j <;> exact ⟨rfl,rfl⟩

theorem head (x extra : Bits) (w : Nat) (h : x.length = w) :
    takeBits w (.slice (x++extra)) = .ok x := by rw [takeBits,←h];simp

theorem two (api : API) (i j : Bool) (xs : S) (x y a b : Bits)
    (hx : x.length = width i) (hy : y.length = width i) :
    act api (bin i j) (.slice (y++b)::.slice (x++a)::xs) = invoke api (bin i j) [x,y] xs := by
  rw [binaryCall,call,head _ _ _ hy,head _ _ _ hx]; rfl

theorem single (api : API) (i j : Bool) (xs : S) (x a : Bits) (hx : x.length = width i) :
    act api (one i j) (.slice (x++a)::xs) = invoke api (one i j) [x] xs := by
  rw [unaryCall,call,head _ _ _ hx]; rfl

theorem order (api : API) (i j : Bool) (xs : S) (x : Bits) (w : Int) (h : x.length < width i) :
    act api (bin i j) (.slice x::.word w::xs) = .error 9 ∧
    act api (bin i j) (.word w::.slice x::xs) = .error 7 := by
  rw [binaryCall,binaryCall,call,call,takeBits,takeBits,ite_eq_left h];exact ⟨rfl,rfl⟩

theorem handoff (api : API) (i j k : Bool) (xs : S) (x y z : Bits) (ops : List Op)
    (hx : x.length = width i) (hy : y.length = width i) (hz : z.length = width i)
    (p : api (bin i j) [x,y] = .ok z) :
    follow api (.slice y::.slice x::xs) (bin i j::one i k::ops) =
      match invoke api (one i k) [z] xs with
      | .error _ => none
      | .ok ys => follow api ys ops := by
  have h := two api i j xs x y [] [] hx hy
  have u := single api i k xs z [] hz
  simp [invoke,p] at h
  rw [List.append_nil] at u
  rw [follow,h];simp only [follow,u]

#guard actual .add1 [] == 34
#guard actual .neg1 [] == 784
#guard actual .add2 [.word 1,.word 2] == 6134

end SliceCalls

#print axioms SliceCalls.direct
#print axioms SliceCalls.whole
#print axioms SliceCalls.wire
#print axioms SliceCalls.full
#print axioms SliceCalls.ge
#print axioms SliceCalls.success
#print axioms SliceCalls.partialRun
#print axioms SliceCalls.threshold
#print axioms SliceCalls.fail
#print axioms SliceCalls.binaryCall
#print axioms SliceCalls.unaryCall
#print axioms SliceCalls.prices
#print axioms SliceCalls.early
#print axioms SliceCalls.late
#print axioms SliceCalls.head
#print axioms SliceCalls.two
#print axioms SliceCalls.single
#print axioms SliceCalls.order
#print axioms SliceCalls.handoff
