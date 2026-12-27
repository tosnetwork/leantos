namespace SlicePairs

-- F93014, F93024 and F93030. Each item consumes two slots.
-- External results are supplied by callers. The saved state is a flag.

inductive Op where
  | shortKey | longKey | testOp | two | zero | one | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .shortKey => [249,48,20]
  | .longKey => [249,48,36]
  | .testOp => [249,48,48]
  | .two => [114]
  | .zero => [112]
  | .one => [113]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::48::20::xs => some (.shortKey,xs)
  | 249::48::36::xs => some (.longKey,xs)
  | 249::48::48::xs => some (.testOp,xs)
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
  deriving BEq

abbrev S := List V

abbrev Arg := Bits × V

structure API where
  bytes : Op → List Arg → Except Nat Bits
  flag : List Arg → Bool

def loop (n : Nat) : Nat → Nat → Nat
  | 0,l => l
  | k+1,l => if 2^(l+1) ≤ n then loop n k (l+1) else l

theorem level (n k l : Nat) (enough : n.log2 ≤ l+k) :
    loop n k l = max l n.log2 := by
  induction k generalizing l with
  | zero => simp only [loop];omega
  | succ k ih =>
    rw [loop]
    by_cases z : n = 0
    · subst n
      simp
    simp only [← Nat.le_log2 z]
    split
    · rw [ih _ (by omega)];omega
    · omega

def price (a : Op) (n : Nat) :=
  match a with
  | .shortKey => 11375+n*630+n*8820/(loop n n 4)
  | .longKey => 30388+n*1280+n*22840/(loop n n 4)
  | .testOp => 20000+n*11800
  | _ => 0

theorem fees (n : Nat) :
    price .shortKey n = 11375+n*630+n*8820/(max 4 n.log2) ∧
    price .longKey n = 30388+n*1280+n*22840/(max 4 n.log2) ∧
    price .testOp n = 20000+n*11800 := by
  have h : n.log2 ≤ 4+n := by have := Nat.log2_le_self n;omega
  simp [price,level n n 4 h]

def readCount : S → Except Nat (Nat × S)
  | [] => .error 2
  | .slice _::_ => .error 7
  | .word n::xs =>
    if 0 ≤ n ∧ n.toNat*2 ≤ xs.length then .ok (n.toNat,xs) else .error 5

def width (a : Op) := if a == .longKey then 768 else 384

def pop (w : Nat) : V → Except Nat Bits
  | .word _ => .error 7
  | .slice b => if b.length < w then .error 9 else .ok (b.take w)

def aux (a : Op) (v : V) : Except Nat V :=
  if a == .testOp then do return .slice (← pop 768 v)
  else match v with
  | .word n => .ok (.word n)
  | _ => .error 7

def gather (a : Op) : Nat → S → List Arg → Except Nat (List Arg × S)
  | 0,xs,acc => .ok (acc,xs)
  | n+1,v::p::xs,acc => do
    let value ← aux a v
    let b ← pop (width a) p
    gather a n xs ((b,value)::acc)
  | _+1,_,_ => .error 2

def invoke (api : API) (a : Op) (args : List Arg) (xs : S) : Except Nat S :=
  if a == .testOp then .ok (.word (if !args.isEmpty && api.flag args then -1 else 0)::xs)
  else do return .slice (← api.bytes a args)::xs

def batch (api : API) (a : Op) (xs : S) : Except Nat S := do
  let (n,rest) ← readCount xs
  let (args,tail) ← gather a n rest []
  invoke api a args tail

def act (api : API) : Op → S → Except Nat S
  | .shortKey,xs => batch api .shortKey xs
  | .longKey,xs => batch api .longKey xs
  | .testOp,xs => batch api .testOp xs
  | .one,xs => .ok (.word 1::xs)
  | .zero,xs => .ok (.word 0::xs)
  | .two,xs => .ok (.word 2::xs)
  | .save,xs => .ok xs
  | .drop,[] => .error 2
  | .drop,_::xs => .ok xs

def base (a : Op) := 10+8*(encode a).length

def actual (a : Op) (xs : S) := base a + match readCount xs with
  | .ok (n,_) => price a n
  | .error _ => 0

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

def checking (a : Op) := a = .shortKey ∨ a = .longKey ∨ a = .testOp

theorem usesBatch (api : API) (a : Op) (kind : checking a) (xs : S) :
    act api a xs = batch api a xs ∧ base a = 34 ∧ (a == .save) = false := by
  rcases kind with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem reject (api : API) (a : Op) (kind : checking a) (xs : S) (c : Nat)
    (h : readCount xs = .error c) :
    act api a xs = .error c ∧ actual a xs = 34 := by
  obtain ⟨e,b,_⟩ := usesBatch api a kind xs
  rw [e,batch,actual,b,h];exact ⟨rfl,rfl⟩

theorem range (n : Int) (xs : S) (bad : n < 0 ∨ xs.length < n.toNat*2) :
    readCount (.word n::xs) = .error 5 := by rw [readCount,ite_eq_right (by omega)]

theorem meter (a : Op) (n : Nat) (xs : S) (ok : n*2 ≤ xs.length) :
    actual a (.word n::xs) = base a + price a n := by
  simp [actual,readCount,ok]

theorem late (api : API) (a : Op) (kind : checking a) (xs : S) (n c : Nat)
    (ok : n*2 ≤ xs.length) (fault : gather a n xs [] = .error c) :
    act api a (.word n::xs) = .error c ∧ actual a (.word n::xs) = 34+price a n := by
  obtain ⟨e,b,_⟩ := usesBatch api a kind (.word n::xs)
  rw [e,meter _ _ _ ok,b]
  simp [batch,readCount,ok,Bind.bind,Except.bind,fault]

def slots (v : Arg) : S := [v.2,.slice v.1]

def stack (vs : List Arg) (xs : S) := V.word vs.length::(vs.flatMap slots ++ xs)

def norm (a : Op) (v : Arg) : Arg :=
  (v.1.take (width a),match v.2 with
    | .slice b => .slice (b.take 768)
    | .word n => .word n)

def valid (a : Op) (v : Arg) : Prop :=
  width a ≤ v.1.length ∧ match v.2 with
    | .slice b => a == .testOp ∧ 768 ≤ b.length
    | .word _ => (a == .testOp) = false

theorem item (a : Op) (v : Arg) (h : valid a v) :
    aux a v.2 = .ok (norm a v).2 ∧ pop (width a) (.slice v.1) = .ok (norm a v).1 := by
  rcases v with ⟨p,b|n⟩
  · simp [valid] at h
    obtain ⟨hlen,rfl,hb⟩ := h
    simp [aux,pop,Nat.not_lt.mpr hb,Nat.not_lt.mpr hlen,norm,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [valid] at h
    simp [aux,h.2,pop,Nat.not_lt.mpr h.1,norm]

theorem consume (a : Op) (args acc : List Arg) (xs : S) (h : ∀ v ∈ args, valid a v) :
    gather a args.length (args.flatMap slots ++ xs) acc =
      .ok ((args.map (norm a)).reverse ++ acc,xs) := by
  induction args generalizing acc with
  | nil => simp [gather]
  | cons v args ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨b,p⟩ := item _ _ h.1
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,slots,List.cons_append,
      List.nil_append,gather,b,p,Bind.bind,Except.bind,List.map_cons,List.reverse_cons]
    exact ih _ h.2

theorem space (args : List Arg) : (args.flatMap slots).length = args.length*2 := by
  induction args with
  | nil => rfl
  | cons v args ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [ih,show (slots v).length = 2 by rfl];omega

theorem ready (api : API) (a : Op) (kind : checking a) (args : List Arg) (xs : S)
    (h : ∀ v ∈ args, valid a v) :
    act api a (stack args xs) = invoke api a (args.map (norm a)).reverse xs ∧
    actual a (stack args xs) = 34+price a args.length := by
  obtain ⟨e,b,_⟩ := usesBatch api a kind (stack args xs)
  rw [e,stack,meter _ _ _ (by rw [List.length_append,space];omega),b]
  have k : readCount (.word args.length::(args.flatMap slots ++ xs)) =
      .ok (args.length,args.flatMap slots ++ xs) := by
    simp [readCount,-List.length_flatMap,space]
  simp [batch,k,Bind.bind,Except.bind,consume _ _ _ _ h]

theorem transfer (api : API) (a : Op) (kind : checking a) (args : List Arg) (xs ys : S)
    (h : ∀ v ∈ args, valid a v) (res : invoke api a (args.map (norm a)).reverse xs = .ok ys)
    (g n t : Nat) (b : Bool) (ops : List Op) (paid : n+(34+price a args.length) ≤ g) :
    run api g n t b (stack args xs) (a::ops) =
      run api g (n+(34+price a args.length)) (t+1) b ys ops := by
  obtain ⟨e,m⟩ := ready api a kind args xs h
  obtain ⟨_,baseEq,save⟩ := usesBatch api a kind xs
  rw [run,baseEq,m,ite_eq_right (by omega),ite_eq_right (by omega),e,res]
  simp [save]

theorem agree (cpp rust : API) (a : Op) (kind : checking a) (args : List Arg) (xs : S)
    (h : ∀ v ∈ args, valid a v)
    (agree : ∀ vs, invoke cpp a vs.reverse xs = invoke rust a vs xs) :
    act cpp a (stack args xs) = invoke rust a (args.map (norm a)) xs := by
  rw [(ready cpp a kind args xs h).1,agree]

theorem emptyFlag (api : API) (xs : S) : act api .testOp (.word 0::xs) = .ok (.word 0::xs) := by
  simpa [stack,invoke] using
    (ready api .testOp (by simp [checking]) [] xs (by simp)).1

theorem badAfter (a : Op) (vs : List Arg) (n c : Nat) (xs : S) (acc : List Arg)
    (ok : ∀ v ∈ vs, valid a v) (fault : ∀ ys, gather a n xs ys = .error c) :
    gather a (vs.length+n) (vs.flatMap slots ++ xs) acc = .error c := by
  induction vs generalizing acc with
  | nil => simp [fault]
  | cons v vs ih =>
    simp only [List.forall_mem_cons] at ok
    obtain ⟨b,p⟩ := item _ _ ok.1
    simp only [List.length_cons,Nat.succ_add,List.flatMap_cons,slots,
      List.cons_append,List.nil_append,gather,b,p,Bind.bind,Except.bind]
    exact ih _ ok.2

theorem shortSlice (a : Op) (v u : V) (bits : Bits) (xs : S) (k : Nat)
    (ok : aux a v = .ok u) (short : bits.length < width a) :
    ∀ acc, gather a (k+1) (v::.slice bits::xs) acc = .error 9 := by
  intro acc
  simp [gather,ok,pop,short,Bind.bind,Except.bind]

theorem bounded (n : Nat) (h : n < 2^30) : loop n 26 4 = max 4 n.log2 ∧
    max 4 n.log2 < 30 := by
  have p : n.log2 < 30 := by
    by_cases z : n = 0
    · simp [z]
    exact (Nat.log2_lt z).mpr h
  exact ⟨level n 26 4 (by omega),by omega⟩

#guard loop 32 26 4 == 5
#guard actual .testOp [.word 0] == 20034
#guard actual .shortKey [.word 1] == 34

end SlicePairs

#print axioms SlicePairs.direct
#print axioms SlicePairs.whole
#print axioms SlicePairs.wire
#print axioms SlicePairs.level
#print axioms SlicePairs.fees
#print axioms SlicePairs.fail
#print axioms SlicePairs.usesBatch
#print axioms SlicePairs.reject
#print axioms SlicePairs.range
#print axioms SlicePairs.meter
#print axioms SlicePairs.late
#print axioms SlicePairs.item
#print axioms SlicePairs.consume
#print axioms SlicePairs.space
#print axioms SlicePairs.ready
#print axioms SlicePairs.transfer
#print axioms SlicePairs.agree
#print axioms SlicePairs.emptyFlag
#print axioms SlicePairs.badAfter
#print axioms SlicePairs.shortSlice
#print axioms SlicePairs.bounded
