namespace WordLiterals

-- F926 and F93031 push fixed integer literals. The model tracks the
-- stack, exit, charge, steps and a commit flag. List heads are stack tops.

inductive Op where
  | l | r | save | eq | drop | dup | swap
  deriving DecidableEq

def encode : Op → List Nat
  | .l => [249,38]
  | .r => [249,48,49]
  | .save => [248,15]
  | .eq => [186]
  | .drop => [48]
  | .dup => [32]
  | .swap => [1]

def read : List Nat → Option (Op × List Nat)
  | 249::38::xs => some (.l,xs)
  | 249::48::49::xs => some (.r,xs)
  | 248::15::xs => some (.save,xs)
  | 186::xs => some (.eq,xs)
  | 48::xs => some (.drop,xs)
  | 32::xs => some (.dup,xs)
  | 1::xs => some (.swap,xs)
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

def value : Bool → Int
  | false => 2^252 + 27742317777372353535851937790883648493
  | true => 52435875175126190479447740508185965837690552500527637822603658699938581184513

def push (r : Bool) : Op := if r then .r else .l

inductive V where
  | word (n : Int)
  | other (id : Nat)

abbrev S := List V

def act : Op → S → Except Nat S
  | .l,xs => .ok (.word (value false)::xs)
  | .r,xs => .ok (.word (value true)::xs)
  | .save,xs => .ok xs
  | .drop,_::xs => .ok xs
  | .dup,x::xs => .ok (x::x::xs)
  | .swap,y::x::xs => .ok (x::y::xs)
  | .eq,.word y::.word x::xs => .ok (.word (if x=y then -1 else 0)::xs)
  | .eq,_::_::_ => .error 7
  | _,_ => .error 2

def fee (a : Op) := 10+8*(encode a).length

abbrev Bill := Int × Nat × Nat × Bool × S

def out (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])

def run (g : Nat) : Nat → Nat → Bool → S → List Op → Bill
  | n,t,b,xs,[] => if g < n+5 then out (n+5) t b else (0,n+5,t+1,true,xs)
  | n,t,b,xs,a::ops =>
    if g < n+fee a then out (n+fee a) t b else
    match act a xs with
    | .error c => if g < n+fee a+50 then out (n+fee a+50) (t+1) b
                  else (c,n+fee a+50,t+2,b,[.word 0])
    | .ok ys => run g (n+fee a) (t+1) (b || a == .save) ys ops

inductive Trace where
  | pay (cost : Nat) (saved : Bool) (more : Trace)
  | done (code : Int) (saved : Bool) (stack : S)

def plan (b : Bool) (xs : S) : List Op → Trace
  | [] => .pay 5 b (.done 0 true xs)
  | a::ops => .pay (fee a) b (match act a xs with
      | .error c => .pay 50 b (.done c b [.word 0])
      | .ok ys => plan (b || a == .save) ys ops)

def settle (g n t : Nat) : Trace → Bill
  | .pay k b more => if n+k ≤ g then settle g (n+k) (t+1) more else out (n+k) t b
  | .done c h ys => (c,n,t,h,ys)

def sum : Trace → Nat
  | .pay k _ more => k+sum more
  | .done .. => 0

def finalCode : Trace → Int
  | .pay _ _ more => finalCode more
  | .done c _ _ => c

theorem splitTrace (g n t : Nat) (b : Bool) (xs : S) (ops : List Op) :
    run g n t b xs ops = settle g n t (plan b xs ops) := by
  induction ops generalizing n t b xs with
  | nil => rw [plan,settle,run];split <;> first | rw [ite_eq_right (by omega)] | rw [ite_eq_left (by omega)];rfl
  | cons a ops ih =>
    rw [plan,settle,run]
    split
    next low => rw [ite_eq_right (by omega)]
    next ok =>
      rw [ite_eq_left (by omega)]
      cases e : act a xs with
      | error c =>
        by_cases lo : g < n+fee a+50
        · simp only [settle,lo,show ¬n+fee a+50 ≤ g by omega,↓reduceIte]
        · simp only [settle,lo,show n+fee a+50 ≤ g by omega,↓reduceIte]
      | ok ys => apply ih

theorem budget (g n t : Nat) (p : Trace) (start : n ≤ g) :
    (settle g n t p).1 = if n+sum p ≤ g then finalCode p else -14 := by
  induction p generalizing n t with
  | done => simp [sum,settle,finalCode,start]
  | pay k b more ih =>
    simp only [settle,sum,finalCode]
    split
    next ok =>
      rw [ih _ _ ok]
      by_cases room : n+k+sum more ≤ g
      · rw [ite_eq_left room];simp [show n+(k+sum more) ≤ g by omega]
      · rw [ite_eq_right room];simp [show ¬n+(k+sum more) ≤ g by omega]
    next low =>
      simp [out,show ¬ n+(k+sum more) ≤ g by omega]

theorem literal : value false = 7237005577332262213973186563042994240857116359379907606001950938285454250989 ∧
    value true = 52435875175126190479447740508185965837690552500527637822603658699938581184513 := by decide

theorem fits (i : Bool) : 0 ≤ value i ∧ value i < 2^256 := by cases i <;> decide

theorem price (i : Bool) : fee (push i) = if i then 34 else 26 := by cases i <;> decide

theorem put (i : Bool) (xs : S) : act (push i) xs = .ok (.word (value i)::xs) := by cases i <;> rfl

theorem check (i j : Bool) (xs : S) :
    act .eq (.word (value j)::.word (value i)::xs) = .ok (.word (if i=j then -1 else 0)::xs) := by
  cases i <;> cases j <;> rfl

theorem nextOp (g n t : Nat) (b : Bool) (i : Bool) (xs : S) (tail : List Op)
    (ok : n+fee (push i) ≤ g) :
    run g n t b xs (push i::tail) = run g (n+fee (push i)) (t+1) b (.word (value i)::xs) tail := by
  rw [run,ite_eq_right (by omega),put]; cases i <;> cases b <;> rfl

def cost (is : List Bool) := (is.map fun i => fee (push i)).sum

def words (is : List Bool) := is.reverse.map fun i => V.word (value i)

theorem series (is : List Bool) (g n t : Nat) (b : Bool) (xs : S) (tail : List Op)
    (ok : n+cost is ≤ g) :
    run g n t b xs (is.map push ++ tail) = run g (n+cost is) (t+is.length) b (words is ++ xs) tail := by
  induction is generalizing xs n t with
  | nil => rfl
  | cons i is ih =>
    rw [show cost (i::is) = fee (push i)+cost is by rfl] at ok ⊢
    rw [List.map_cons,List.cons_append,nextOp _ _ _ _ _ _ _ (by omega),ih _ _ _ (by omega)]
    simp [words,Nat.add_assoc,Nat.add_comm 1]

theorem composed (ops : List Op) (xs : S) (g : Nat) (h : (ops.flatMap encode).length ≤ 127) :
    (packet (pack (ops.flatMap encode))).map (fun p => run g 0 0 false xs p) =
      some (settle g 0 0 (plan false xs ops)) := by rw [wire _ h,Option.map_some,splitTrace]

theorem dropEmpty (g n t : Nat) (b : Bool) (tail : List Op) (h : n+68 ≤ g) :
    run g n t b [] (.drop::tail) = (2,n+68,t+2,b,[.word 0]) := by
  simp [run,fee,encode,act,show ¬g<n+18 by omega,show ¬g<n+68 by omega,Nat.add_assoc]

theorem typeError (g n t w : Nat) (b : Bool) (i : Bool) (xs : S) (tail : List Op)
    (ok : n+fee (push i)+68 ≤ g) :
    run g n t b (.other w::xs) (push i::.eq::tail) =
    (7,n+fee (push i)+68,t+3,b,[.word 0]) := by
  rw [nextOp _ _ _ _ _ _ _ (by omega)]
  rw [run,show fee .eq = 18 by rfl,ite_eq_right (by omega),show act .eq (.word (value i)::.other w::xs) = .error 7 by rfl]
  simp only [show ¬g<n+fee (push i)+18+50 by omega,↓reduceIte]
  rfl

theorem changed (g n t : Nat) (b : Bool) (i j : Bool) (xs : S) (tail : List Op)
    (ok : n+fee (push i)+fee (push j)+18 ≤ g) :
    run g n t b xs (push i::push j::.eq::tail) =
    run g (n+fee (push i)+fee (push j)+18) (t+3) b (.word (if i=j then -1 else 0)::xs) tail := by
  rw [nextOp _ _ _ _ _ _ _ (by omega),nextOp _ _ _ _ _ _ _ (by omega)]
  rw [run,show fee .eq = 18 by rfl,ite_eq_right (by omega),check]
  cases b <;> rfl

#guard fee .l == 26 && fee .r == 34
#guard (run 83 0 0 false [] [.l,.r,.eq]).1 == 0
#guard (run 82 0 0 false [] [.l,.r,.eq]).1 == -14

end WordLiterals

#print axioms WordLiterals.direct
#print axioms WordLiterals.whole
#print axioms WordLiterals.wire
#print axioms WordLiterals.splitTrace
#print axioms WordLiterals.budget
#print axioms WordLiterals.literal
#print axioms WordLiterals.fits
#print axioms WordLiterals.price
#print axioms WordLiterals.put
#print axioms WordLiterals.check
#print axioms WordLiterals.nextOp
#print axioms WordLiterals.series
#print axioms WordLiterals.composed
#print axioms WordLiterals.dropEmpty
#print axioms WordLiterals.typeError
#print axioms WordLiterals.changed
