namespace ExtensionCalls
inductive Op where
  | four | three | suite | fee | lanes | one | path | drop | save
  deriving DecidableEq
def encode : Op → List Nat
  | .four => [249,49,0]
  | .three => [249,49,1]
  | .suite => [249,49,2]
  | .fee => [249,49,3]
  | .lanes => [249,50,0]
  | .one => [249,50,1]
  | .path => [249,50,2]
  | .drop => [48]
  | .save => [248,15]
def read : List Nat → Option (Op × List Nat)
  | 249::49::0::xs => some (.four,xs)
  | 249::49::1::xs => some (.three,xs)
  | 249::49::2::xs => some (.suite,xs)
  | 249::49::3::xs => some (.fee,xs)
  | 249::50::0::xs => some (.lanes,xs)
  | 249::50::1::xs => some (.one,xs)
  | 249::50::2::xs => some (.path,xs)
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


inductive V where
  | word (i : Int)
  | cell (id : Nat)
  | other
  deriving BEq
abbrev S := List V
inductive Field where
  | cell | bounded (lo hi : Int) | unsigned | lane | any
def shape : Op → List Field
  | .four => [.cell,.cell,.cell,.cell]
  | .three => [.cell,.cell,.cell]
  | .suite => [.bounded 0 256,.cell,.cell,.cell,.cell]
  | .fee => [.cell,.cell,.bounded 0 (2^20),.bounded 0 (2^256)]
  | .lanes | .one => List.replicate 8 .lane
  | .path => [.bounded 1 65,.unsigned,.cell,.lane,.lane]
  | .drop => [.any]
  | .save => []
def price : Op → Nat
  | .three => 20000
  | .lanes | .one => 2800
  | .path => 500
  | _ => 0
def test (ok : Int → Bool) : Field → V → Nat
  | .any,_ | .cell,.cell _ => 0
  | .bounded l h,.word x => if l ≤ x ∧ x < h then 0 else 5
  | .unsigned,.word x => if x ≥ 0 then 0 else 5
  | .lane,.word x => if ok x then 0 else 5
  | _,_ => 7
def fields (ok : Int → Bool) : List Field → S → Nat
  | [],_ => 0
  | _,[] => 2
  | f::fs,x::xs => if test ok f x = 0 then fields ok fs xs else test ok f x
def post (v17 : Bool) : Op → S → Nat
  | .suite,.word n::_ => if 1 ≤ n ∧ n ≤ (if v17 then 6 else 4) then 0 else 5
  | .path,.word d::.word i::_ => if i < 7^d.toNat then 0 else 5
  | _,_ => 0
def check (ok : Int → Bool) (v17 : Bool) (a : Op) (xs : S) :=
  if xs.length < (shape a).length then 2 else
  if fields ok (shape a) xs = 0 then post v17 a xs else fields ok (shape a) xs
def upfront (a : Op) (xs : S) :=
  if xs.length < (shape a).length then 0 else price a
theorem short (ok : Int → Bool) (v : Bool) (a : Op) (xs : S) (h : xs.length < (shape a).length) :
    check ok v a xs = 2 ∧ upfront a xs = 0 := by simp [check,upfront,h]
theorem first (ok : Int → Bool) (f : Field) (fs : List Field) (x : V) (xs : S)
    (h : test ok f x ≠ 0) : fields ok (f::fs) (x::xs) = test ok f x := by simp [fields,h]
theorem prior (ok : Int → Bool) (v : Bool) (a : Op) (xs : S)
    (d : (shape a).length ≤ xs.length) (h : fields ok (shape a) xs ≠ 0) :
    check ok v a xs = fields ok (shape a) xs ∧ upfront a xs = price a := by
  simp [check,upfront,Nat.not_lt.mpr d,h]
theorem fees : price .three = 20000 ∧ price .lanes = 2800 ∧ price .one = 2800 ∧ price .path = 500 ∧
    price .fee = 0 ∧ price .four = 0 ∧ price .suite = 0 := by decide
theorem tagged (ok : Int → Bool) (v : Bool) (k s c m : Nat) (n : Int) (xs : S) (h : 0 ≤ n ∧ n < 256) :
    check ok v .suite (.word n::.cell k::.cell s::.cell c::.cell m::xs) =
    if 1 ≤ n ∧ n ≤ (if v then 6 else 4) then 0 else 5 := by
  simp [check,shape,fields,test,h.1,h.2,post]; omega
theorem afterFields (ok : Int → Bool) (v : Bool) (xs : S)
    (d : 5 ≤ xs.length) (h : fields ok (shape .path) xs = 0) :
    check ok v .path xs = post v .path xs := by
  have hh : (shape .path).length ≤ xs.length := d
  simp [check,h,Nat.not_lt.mpr hh]
structure Receipt where
  charges : List Nat
  state : List Nat
  result : Except Nat (List Int)
abbrev API := List Nat → Op → S → Receipt
def prepare (api : API) (ok : Int → Bool) (v : Bool) (state : List Nat) (a : Op) (xs : S) : Receipt :=
  if check ok v a xs ≠ 0 then ⟨[],state,.error (check ok v a xs)⟩ else
  if a == .drop || a == .save then ⟨[],state,.ok []⟩ else
  api state a (xs.take (shape a).length).reverse
def pay (g : Nat) : Nat → List Nat → Except Nat Nat
  | n,[] => .ok n
  | n,p::ps => if g < n+p then .error (n+p) else pay g (n+p) ps
theorem paid (g n : Nat) (ps : List Nat) (h : n+ps.sum ≤ g) : pay g n ps = .ok (n+ps.sum) := by
  induction ps generalizing n with
  | nil => simp [pay]
  | cons p ps ih =>
    simp only [List.sum_cons] at h ⊢
    rw [pay,ite_eq_right (by omega),ih _ (by omega),Nat.add_assoc]
theorem cutoff (g n p : Nat) (ps tail : List Nat) (h : n+ps.sum ≤ g) (bad : g < n+ps.sum+p) :
    pay g n (ps++p::tail) = .error (n+ps.sum+p) := by
  induction ps generalizing n with
  | nil => simp at bad; simp [pay,bad]
  | cons q ps ih =>
    simp only [List.sum_cons,List.cons_append] at h bad ⊢
    rw [pay,ite_eq_right (by omega),ih _ (by omega) (by omega),Nat.add_assoc n q ps.sum]
def base (a : Op) := 10+8*(encode a).length
def rest (a : Op) (xs : S) (out : List Int) := out.reverse.map V.word ++ xs.drop (shape a).length
abbrev Bill := Int × Nat × Nat × Bool × S
def exhausted (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])
def run (api : API) (ok : Int → Bool) (v : Bool) (g : Nat) : List Nat → Nat → Nat → Bool → S → List Op → Bill
  | _,n,t,b,xs,[] => if g < n+5 then exhausted (n+5) t b else (0,n+5,t+1,true,xs)
  | st,n,t,b,xs,a::ops =>
    let r := prepare api ok v st a xs
    match pay g n (base a::upfront a xs::r.charges) with
    | .error m => exhausted m t b
    | .ok m =>
      match r.result with
      | .error c => if g < m+50 then exhausted (m+50) (t+1) b else (c,m+50,t+2,b,[.word 0])
      | .ok z => run api ok v g r.state m (t+1) (b || a == .save) (rest a xs z) ops
theorem transfer (api : API) (ok : Int → Bool) (v : Bool) (st : List Nat) (g n t : Nat) (b : Bool)
    (xs : S) (a : Op) (ops : List Op) (z : List Int) (r : Receipt)
    (h : prepare api ok v st a xs = r) (e : r.result = .ok z)
    (funds : n+(base a::upfront a xs::r.charges).sum ≤ g) :
    run api ok v g st n t b xs (a::ops) =
    run api ok v g r.state (n+(base a::upfront a xs::r.charges).sum) (t+1)
      (b || a == .save) (rest a xs z) ops := by
  simp only [run,h,paid _ _ _ funds,e]
theorem reject (api : API) (ok : Int → Bool) (v : Bool) (st : List Nat) (g n t c : Nat) (b : Bool)
    (xs : S) (a : Op) (ops : List Op)
    (h : check ok v a xs = c) (e : c ≠ 0)
    (funds : n+base a+upfront a xs+50 ≤ g) :
    run api ok v g st n t b xs (a::ops) =
      (Int.ofNat c,n+base a+upfront a xs+50,t+2,b,[.word 0]) := by
  rw [run]
  simp [prepare,h,e,pay,show ¬g < n+base a by omega,show ¬g < n+base a+upfront a xs by omega,Nat.not_lt.mpr funds]
theorem suffix (a : Op) (xs tail : S) (z : List Int) (h : xs.length = (shape a).length) :
    rest a (xs++tail) z = z.reverse.map V.word ++ tail := by simp [rest,←h]
theorem link (api : API) (ok : Int → Bool) (v : Bool) (st : List Nat) (g n t : Nat) (b : Bool)
    (xs tail : S) (a : Op) (ops : List Op) (z : List Int) (ps : List Nat) (next : List Nat)
    (h : xs.length = (shape a).length) (yes : check ok v a (xs++tail) = 0)
    (call : (a == .drop || a == .save) = false)
    (reply : api st a xs.reverse = ⟨ps,next,.ok z⟩)
    (funds : n+(base a::price a::ps).sum ≤ g) :
    run api ok v g st n t b (xs++tail) (a::ops) =
    run api ok v g next (n+(base a::price a::ps).sum) (t+1) (b || a == .save)
      (z.reverse.map V.word ++ tail) ops := by
  have ready : prepare api ok v st a (xs++tail) = ⟨ps,next,.ok z⟩ := by
    simp [prepare,yes,call,←h,reply]
  have cost : upfront a (xs++tail) = price a := by simp [upfront,←h]; omega
  rw [transfer api ok v st g n t b _ a ops z _ ready rfl (by rw [cost]; exact funds)]
  rw [cost,suffix _ _ _ _ h]
theorem width (a : Op) (xs : S) (z : List Int) (h : (shape a).length ≤ xs.length) :
    (rest a xs z).length + (shape a).length = xs.length + z.length := by
  simp [rest]; omega
inductive Charge where
  | load (key : Nat)
  | fixed (n : Nat)
def meter : List Nat → List Charge → List Nat × List Nat
  | st,[] => ([],st)
  | st,.load i::xs =>
    let (gs,last) := meter (i::st) xs
    ((if i ∈ st then 25 else 100)::gs,last)
  | st,.fixed n::xs =>
    let (gs,last) := meter st xs
    (n::gs,last)
theorem joined (st : List Nat) (x y : List Charge) :
    meter st (x++y) = ((meter st x).1 ++ (meter (meter st x).2 y).1,(meter (meter st x).2 y).2) := by
  induction x generalizing st with
  | nil => simp [meter]
  | cons a xs ih => cases a <;> simp [meter,ih]
theorem repeated (st : List Nat) (i : Nat) (xs : List Charge) :
    (meter st (.load i::.load i::xs)).1 =
    (if i ∈ st then 25 else 100)::25::(meter (i::i::st) xs).1 := by simp [meter]
theorem seen (st : List Nat) (i : Nat) (xs : List Charge) :
    i ∈ (meter st xs).2 ↔ i ∈ st ∨ Charge.load i ∈ xs := by
  induction xs generalizing st with
  | nil => simp [meter]
  | cons a xs ih => cases a <;> simp [meter,ih] <;> grind
def output (a : Op) (flag : Bool) (lanes : Vector Int 8) (root : Int) : List Int :=
  match a with
  | .four | .three | .suite | .fee => [if flag then -1 else 0]
  | .lanes => lanes.toList
  | .one => [lanes[0]]
  | .path => [root]
  | _ => []
theorem count (a : Op) (flag : Bool) (lanes : Vector Int 8) (root : Int) :
    (output a flag lanes root).length =
      match a with
      | .lanes => 8
      | .drop | .save => 0
      | _ => 1 := by cases a <;> simp [output]
theorem boolResult (a : Op) (flag : Bool) (lanes : Vector Int 8) (root : Int)
    (h : a = .four ∨ a = .three ∨ a = .suite ∨ a = .fee) :
    output a flag lanes root = [if flag then -1 else 0] := by
  rcases h with h|h|h|h <;> subst a <;> rfl
end ExtensionCalls
#print axioms ExtensionCalls.direct
#print axioms ExtensionCalls.whole
#print axioms ExtensionCalls.wire
#print axioms ExtensionCalls.short
#print axioms ExtensionCalls.first
#print axioms ExtensionCalls.prior
#print axioms ExtensionCalls.fees
#print axioms ExtensionCalls.tagged
#print axioms ExtensionCalls.afterFields
#print axioms ExtensionCalls.paid
#print axioms ExtensionCalls.cutoff
#print axioms ExtensionCalls.transfer
#print axioms ExtensionCalls.reject
#print axioms ExtensionCalls.suffix
#print axioms ExtensionCalls.link
#print axioms ExtensionCalls.width
#print axioms ExtensionCalls.joined
#print axioms ExtensionCalls.repeated
#print axioms ExtensionCalls.seen
#print axioms ExtensionCalls.count
#print axioms ExtensionCalls.boolResult

namespace ExtensionCalls
#guard upfront .three [.cell 0,.cell 1] == 0
#guard upfront .three [.word 0,.cell 1,.cell 2] == 20000
#guard check (fun _ => true) false .suite [.word 5,.cell 0,.cell 1,.cell 2,.cell 3] == 5
#guard check (fun _ => true) true .suite [.word 5,.cell 0,.cell 1,.cell 2,.cell 3] == 0
#guard check (fun _ => true) false .suite [.word 5,.word 0,.cell 1,.cell 2,.cell 3] == 7
#guard check (fun _ => true) true .path [.word 1,.word 7,.cell 0,.word 0,.word 0] == 5
#guard (meter [] [.load 4,.fixed 9,.load 4,.load 8]).1 == [100,9,25,100]
#guard (match pay 125 0 [100,25] with | .ok n => n == 125 | _ => false)
#guard (match pay 124 0 [100,25,9] with | .error n => n == 125 | _ => false)
end ExtensionCalls
