namespace WordCalls

-- F920 through F925 and B7F921 through B7F925. The caller supplies
-- opaque results. A quiet call still raises depth and type exceptions.
-- The optional input filter only covers the indicated unsigned arguments.

inductive Op where
  | hashOp | check | add | sub | mul | build | qcheck | qadd | qsub | qmul | qbuild | drop | save | zero | one
  deriving DecidableEq

def encode : Op → List Nat
  | .hashOp => [249,32]
  | .check => [249,33]
  | .add => [249,34]
  | .sub => [249,35]
  | .mul => [249,36]
  | .build => [249,37]
  | .qcheck => [183,249,33]
  | .qadd => [183,249,34]
  | .qsub => [183,249,35]
  | .qmul => [183,249,36]
  | .qbuild => [183,249,37]
  | .drop => [48]
  | .save => [248,15]
  | .zero => [112]
  | .one => [113]

def read : List Nat → Option (Op × List Nat)
  | 249::32::xs => some (.hashOp,xs)
  | 249::33::xs => some (.check,xs)
  | 249::34::xs => some (.add,xs)
  | 249::35::xs => some (.sub,xs)
  | 249::36::xs => some (.mul,xs)
  | 249::37::xs => some (.build,xs)
  | 183::249::33::xs => some (.qcheck,xs)
  | 183::249::34::xs => some (.qadd,xs)
  | 183::249::35::xs => some (.qsub,xs)
  | 183::249::36::xs => some (.qmul,xs)
  | 183::249::37::xs => some (.qbuild,xs)
  | 48::xs => some (.drop,xs)
  | 248::15::xs => some (.save,xs)
  | 112::xs => some (.zero,xs)
  | 113::xs => some (.one,xs)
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
  | other
  | word (n : Int)
  deriving BEq

abbrev S := List V

def plain : Op → Op
  | .qcheck => .check
  | .qadd => .add
  | .qsub => .sub
  | .qmul => .mul
  | .qbuild => .build
  | a => a

def quiet (a : Op) := a != plain a

def arity (a : Op) := match plain a with
  | .check | .build => 1
  | .hashOp | .add | .sub | .mul => 2
  | _ => 0

def price (a : Op) := match plain a with
  | .check => 200
  | .build => 750
  | .mul => 2000
  | .hashOp | .add | .sub => 600
  | _ => 0

def base (a : Op) := 10+8*(encode a).length

def prep (a : Op) (xs : S) : Except Nat (List Int × S) :=
  match arity a,xs with
  | 1,.word x::tail => .ok ([x],tail)
  | 1,.other::_ => .error 7
  | 2,.word y::.word x::tail => .ok ([x,y],tail)
  | 2,_::_::_ => .error 7
  | _,_ => .error 2

abbrev API := Op → List Int → Option Int

def payload (a : Op) (r : Int) (xs : S) :=
  if plain a == .check then xs else V.word r::xs

def finish (a : Op) (xs : S) : Option Int → Except Nat S
  | none => if quiet a then .ok (.word 0::xs) else .error 5
  | some r => .ok (if quiet a then .word (-1)::payload a r xs else payload a r xs)

def act (api : API) (a : Op) (xs : S) : Except Nat S :=
  if arity a = 0 then
    match a,xs with
    | .drop,_::tail => .ok tail
    | .drop,[] => .error 2
    | .zero,_ => .ok (.word 0::xs)
    | .one,_ => .ok (.word 1::xs)
    | _,_ => .ok xs
  else do
    let (args,tail) ← prep a xs
    finish a tail (api (plain a) args)

def actual (a : Op) (xs : S) := base a + match prep a xs with
  | .ok _ => price a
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

theorem fixed (a : Op) (h : arity a ≠ 0) :
    (arity a = 1 ∨ arity a = 2) ∧
    base a = (if quiet a then 34 else 26) ∧
    arity (plain a) = arity a ∧ price (plain a) = price a ∧
    plain (plain a) = plain a ∧ (a == .save) = false := by
  cases a <;> first | decide | exact (h rfl).elim

theorem one (a : Op) (h : arity a = 1) (x : Int) (xs : S) :
    prep a (.word x::xs) = .ok ([x],xs) := by simp [prep,h]

theorem two (a : Op) (h : arity a = 2) (x y : Int) (xs : S) :
    prep a (.word y::.word x::xs) = .ok ([x,y],xs) := by simp [prep,h]

theorem short (a : Op) (xs : S) (h : xs.length < arity a) :
    prep a xs = .error 2 := by
  obtain (e|e) := (fixed a (by omega)).1
  · have z : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      cases xs <;> simp at h ⊢ <;> omega)
    simp [z,prep,e]
  · cases xs with
    | nil => simp [prep,e]
    | cons x xs =>
      cases xs with
      | nil => simp [prep,e]
      | cons => simp at h;omega

theorem wrong (a : Op) (xs : S) :
    (arity a = 1 → prep a (.other::xs) = .error 7) ∧
    (arity a = 2 → ∀ v, prep a (v::.other::xs) = .error 7 ∧
      prep a (.other::v::xs) = .error 7) := by
  constructor
  · intro h; simp [prep,h]
  · intro h v;cases v <;> simp [prep,h]

theorem reject (api : API) (a : Op) (xs : S) (c : Nat) (h : arity a ≠ 0)
    (bad : prep a xs = .error c) :
    act api a xs = .error c ∧ actual a xs = base a := by
  simp [actual,act,h,bad,Bind.bind,Except.bind]

theorem invoke (api : API) (a : Op) (xs tail : S) (args : List Int)
    (h : arity a ≠ 0) (ok : prep a xs = .ok (args,tail)) :
    act api a xs = finish a tail (api (plain a) args) ∧ actual a xs = base a + price a := by
  simp [actual,act,h,ok,Bind.bind,Except.bind]

theorem modes (api : API) (a : Op) (xs : S) (h : quiet a = true) :
    prep (plain a) xs = prep a xs ∧ actual a xs = actual (plain a) xs + 8 ∧
    (∀ args tail, prep a xs = .ok (args,tail) →
      match api (plain a) args with
      | none => act api a xs = .ok (.word 0::tail) ∧ act api (plain a) xs = .error 5
      | some r => act api a xs = .ok (.word (-1)::payload a r tail) ∧
          act api (plain a) xs = .ok (payload a r tail)) := by
  have nz : arity a ≠ 0 := by cases a <;> first | decide | contradiction
  obtain ⟨_,b,e,p,i,_⟩ := fixed a nz
  have q : quiet (plain a) = false := by simp [quiet,i]
  have b' := (fixed (plain a) (by omega)).2.1
  have pre : prep (plain a) xs = prep a xs := by simp [prep,e]
  refine ⟨pre,?_,?_⟩
  · simp [actual,b,h,b',q,pre,p];omega
  intro args tail ok
  rw [(invoke api a xs tail args nz ok).1,
    (invoke api (plain a) xs tail args (by omega) (pre.trans ok)).1,i]
  cases api (plain a) args <;> simp [finish,h,q,payload,i]

theorem transfer (api : API) (a : Op) (xs tail ys : S) (args : List Int)
    (h : arity a ≠ 0) (ok : prep a xs = .ok (args,tail))
    (res : finish a tail (api (plain a) args) = .ok ys)
    (g n t : Nat) (b : Bool) (ops : List Op) (paid : n+(base a+price a) ≤ g) :
    run api g n t b xs (a::ops) =
      run api g (n+(base a+price a)) (t+1) b ys ops := by
  obtain ⟨e,m⟩ := invoke api a xs tail args h ok
  obtain ⟨_,_,_,_,_,save⟩ := fixed a h
  rw [run,m,ite_eq_right (by omega),ite_eq_right (by omega),e,res]
  simp [save]

theorem prices :
    [Op.hashOp,.check,.add,.sub,.mul,.build,.qcheck,.qadd,.qsub,.qmul,.qbuild].map price =
    [600,200,600,600,2000,750,200,600,600,2000,750] := by decide

theorem checked (api : API) (xs : S) (x r : Int) (h : api .check [x] = some r) :
    act api .check (.word x::xs) = .ok xs ∧
    act api .qcheck (.word x::xs) = .ok (.word (-1)::xs) := by
  simp [act,prep,arity,plain,Bind.bind,Except.bind,h,finish,quiet,payload]

theorem afterCharge (api : API) (a : Op) (xs tail : S) (args : List Int)
    (h : arity a ≠ 0) (loud : quiet a = false) (ok : prep a xs = .ok (args,tail))
    (refused : api (plain a) args = none)
    (g n t : Nat) (b : Bool) (ops : List Op) (paid : n+(26+price a)+50 ≤ g) :
    run api g n t b xs (a::ops) = (5,n+(26+price a)+50,t+2,b,[.word 0]) := by
  obtain ⟨e,m⟩ := invoke api a xs tail args h ok
  rw [refused, finish, ite_eq_right (by simp [loud])] at e
  have unit : base a = 26 := by simp [(fixed _ h).2.1,loud]
  rw [fail _ _ _ _ _ _ _ _ _ e,m,unit,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rfl

inductive Steps (api : API) : S → List Op → Nat → S → Prop where
  | done (xs) : Steps api xs [] 0 xs
  | next {a xs ys zs args tail rest cost} (h : arity a ≠ 0)
      (prepOk : prep a xs = .ok (args,tail))
      (result : finish a tail (api (plain a) args) = .ok ys)
      (more : Steps api ys rest cost zs) :
      Steps api xs (a::rest) (base a + price a + cost) zs

theorem chain (api : API) (xs ys : S) (code tail : List Op) (total g n t : Nat) (b : Bool)
    (steps : Steps api xs code total ys) (enough : n+total ≤ g) :
    run api g n t b xs (code ++ tail) =
      run api g (n+total) (t+code.length) b ys tail := by
  induction steps generalizing n t with
  | done => simp
  | next h ok res _ ih =>
    rw [List.cons_append,transfer _ _ _ _ _ _ h ok res _ _ _ _ _ (by omega),ih _ _ (by omega)]
    simp [Nat.add_left_comm,Nat.add_comm]

def representable (i : Int) : Bool := 0 ≤ i && i < 2^256

def gated (raw : API) (a : Op) (args : List Int) : Option Int :=
  if a == .hashOp || a == .check || a == .add || a == .sub then
    if args.all representable then raw a args else none
  else raw a args

theorem format (raw : API) (a : Op) (args : List Int)
    (h : a = .hashOp ∨ a = .check ∨ a = .add ∨ a = .sub) :
    gated raw a args = if ∀ v ∈ args, 0 ≤ v ∧ v < 2^256 then raw a args else none := by
  have valid : (a == .hashOp || a == .check || a == .add || a == .sub) = true := by
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  simp [gated,valid,List.all_eq_true,representable]

#guard (run (fun _ _ => none) 84 0 0 false [.other] [.qadd]).1 == 2
#guard (run (fun _ _ => none) 84 0 0 false [.other,.word 1] [.qadd]).1 == 7
#guard (run (fun _ _ => none) 676 0 0 false [.word 1,.word 2] [.add]).1 == 5
#guard (run (fun _ _ => none) 639 0 0 false [.word 1,.word 2] [.qadd]).1 == 0

end WordCalls

#print axioms WordCalls.direct
#print axioms WordCalls.whole
#print axioms WordCalls.wire
#print axioms WordCalls.fail
#print axioms WordCalls.fixed
#print axioms WordCalls.one
#print axioms WordCalls.two
#print axioms WordCalls.short
#print axioms WordCalls.wrong
#print axioms WordCalls.reject
#print axioms WordCalls.invoke
#print axioms WordCalls.modes
#print axioms WordCalls.transfer
#print axioms WordCalls.prices
#print axioms WordCalls.checked
#print axioms WordCalls.afterCharge
#print axioms WordCalls.chain
#print axioms WordCalls.format
