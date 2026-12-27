namespace SliceChecks

-- F93000, F93002 and F93003. The single call charges after checking
-- stack depth. The variable forms check the header and count first.
-- All external calls are opaque. The saved state is a flag.

inductive Op where
  | single | shared | pairs | two | zero | one | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .single => [249,48,0]
  | .shared => [249,48,2]
  | .pairs => [249,48,3]
  | .two => [114]
  | .zero => [112]
  | .one => [113]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::48::0::xs => some (.single,xs)
  | 249::48::2::xs => some (.shared,xs)
  | 249::48::3::xs => some (.pairs,xs)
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

abbrev Arg := Bits × Bits

abbrev API := Op → List Arg → Bits → Bool

def asBits : V → Except Nat Bits
  | .slice x => .ok x
  | _ => .error 7

def cut (w : Nat) (v : V) : Except Nat Bits := do
  let x ← asBits v
  if x.length < w then .error 9 else .ok (x.take w)

def aligned (x : Bits) : Except Nat Bits :=
  if x.length % 8 = 0 then .ok x else .error 9

def answer (b : Bool) (xs : S) := V.word (if b then -1 else 0)::xs

def gather (shared : Option Bits) : Nat → S → List Arg → Except Nat (List Arg × S)
  | 0,xs,acc => .ok (acc,xs)
  | n+1,xs,acc => do
    let (msg,rest) ← match shared,xs with
      | some msg,ys => .ok (msg,ys)
      | none,[] => .error 2
      | none,v::ys => do pure (← aligned (← asBits v),ys)
    let pk::tail := rest | .error 2
    gather shared n tail ((← cut 384 pk,msg)::acc)

inductive Frame where
  | one (sig msg pk : V) (tail : S)
  | many (sig : Bits) (shared : Option Bits) (n : Nat) (xs : S)

def charge : Frame → Nat
  | .one .. => 61000
  | .many _ (some _) n _ => 58000+3000*n
  | .many _ none n _ => 38500+22500*n

def checkedCount (sig : Bits) (msg : Option Bits) (v : V) (xs : S) : Except Nat Frame :=
  match v with
  | .slice _ => .error 7
  | .word n =>
    if 0 ≤ n ∧ n.toNat*(if msg.isSome then 1 else 2) ≤ xs.length
    then .ok (.many sig msg n.toNat xs) else .error 5

def prep : Op → S → Except Nat Frame
  | .single,s::m::p::xs => .ok (.one s m p xs)
  | .shared,s::m::n::xs => do checkedCount (← asBits s) (some (← asBits m)) n xs
  | .pairs,s::n::xs => do checkedCount (← asBits s) none n xs
  | _,_ => .error 2

def eval (api : API) : Frame → Except Nat S
  | .one s m p xs => do
    let sig ← cut 768 s
    let msg ← aligned (← asBits m)
    let pk ← cut 384 p
    return answer (api .single [(pk,msg)] sig) xs
  | .many s shared n xs => do
    let (args,tail) ← gather shared n xs []
    if let some msg := shared then
      let _ ← aligned msg
    let sig ← cut 768 (.slice s)
    let op := if shared.isSome then Op.shared else Op.pairs
    return answer (n != 0 && api op args sig) tail

def act (api : API) : Op → S → Except Nat S
  | .one,xs => .ok (.word 1::xs)
  | .zero,xs => .ok (.word 0::xs)
  | .two,xs => .ok (.word 2::xs)
  | .save,xs => .ok xs
  | .drop,[] => .error 2
  | .drop,_::xs => .ok xs
  | .single,xs => do eval api (← prep .single xs)
  | .shared,xs => do eval api (← prep .shared xs)
  | .pairs,xs => do eval api (← prep .pairs xs)

def base (a : Op) := 10+8*(encode a).length

def actual (a : Op) (xs : S) := base a + match prep a xs with
  | .ok f => charge f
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

def checking (a : Op) := a = .single ∨ a = .shared ∨ a = .pairs

theorem reject (api : API) (a : Op) (xs : S) (c : Nat) (kind : checking a)
    (h : prep a xs = .error c) :
    act api a xs = .error c ∧ actual a xs = 34 := by
  rcases kind with rfl|rfl|rfl <;> rw [act,actual,h] <;> exact ⟨rfl,rfl⟩

theorem admit (api : API) (a : Op) (xs : S) (f : Frame) (kind : checking a)
    (h : prep a xs = .ok f) :
    act api a xs = eval api f ∧ actual a xs = 34 + charge f := by
  rcases kind with rfl|rfl|rfl <;> rw [act,actual,h] <;> exact ⟨rfl,rfl⟩

theorem transfer (api : API) (a : Op) (xs ys : S) (f : Frame) (kind : checking a)
    (h : prep a xs = .ok f) (res : eval api f = .ok ys) (g n t : Nat) (b : Bool)
    (tail : List Op) (paid : n+(34+charge f) ≤ g) :
    run api g n t b xs (a::tail) = run api g (n+(34+charge f)) (t+1) b ys tail := by
  obtain ⟨actEq,price⟩ := admit api a xs f kind h
  have baseEq : base a = 34 := by rcases kind with rfl|rfl|rfl <;> rfl
  have save : (a == .save) = false := by rcases kind with rfl|rfl|rfl <;> rfl
  rw [run,baseEq,price,ite_eq_right (by omega),ite_eq_right (by omega),actEq,res]
  simp [save]

theorem invalid (sig : Bits) (msg : Option Bits) (n : Int) (xs : S)
    (bad : n < 0 ∨ xs.length < n.toNat*(if msg.isSome then 1 else 2)) :
    checkedCount sig msg (.word n) xs = .error 5 := by
  rw [checkedCount,ite_eq_right (by omega)]

theorem single (api : API) (s m p : Bits) (xs : S)
    (hs : 768 ≤ s.length) (hm : m.length%8 = 0) (hp : 384 ≤ p.length) :
    eval api (.one (.slice s) (.slice m) (.slice p) xs) =
      .ok (answer (api .single [(p.take 384,m)] (s.take 768)) xs) := by
  simp [eval,cut,aligned,asBits,hm,Nat.not_lt.mpr hs,Nat.not_lt.mpr hp,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

def slots (shared : Option Bits) (v : Arg) : S :=
  if shared.isSome then [.slice v.1] else [.slice v.2,.slice v.1]

def adapt (shared : Option Bits) (v : Arg) : Arg := (v.1.take 384,shared.getD v.2)

theorem consume (msg : Option Bits) (args acc : List Arg) (xs : S)
    (ok : ∀ v ∈ args, 384 ≤ v.1.length ∧ (msg = none → v.2.length % 8 = 0)) :
    gather msg args.length (args.flatMap (slots msg) ++ xs) acc =
      .ok ((args.map (adapt msg)).reverse ++ acc,xs) := by
  induction args generalizing acc with
  | nil => simp [gather]
  | cons v args ih =>
    simp only [List.forall_mem_cons] at ok
    have hp := Nat.not_lt.mpr ok.1.1
    cases msg with
    | none =>
      have hm := ok.1.2 rfl
      simp only [List.length_cons,List.flatMap_cons,List.append_assoc,List.map_cons,
        List.reverse_cons]
      rw [show slots none v = [.slice v.2,.slice v.1] by rfl]
      simp only [List.cons_append,List.nil_append,gather,asBits,aligned,hm,cut,hp,
        ↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact ih _ ok.2
    | some m =>
      simp only [List.length_cons,List.flatMap_cons,List.append_assoc,List.map_cons,
        List.reverse_cons]
      rw [show slots (some m) v = [.slice v.1] by rfl]
      simp only [List.cons_append,List.nil_append,gather,asBits,cut,hp,
        ↓reduceIte,Bind.bind,Except.bind]
      exact ih _ ok.2

theorem space (msg : Option Bits) (args : List Arg) :
    (args.flatMap (slots msg)).length = args.length*(if msg.isSome then 1 else 2) := by
  induction args with
  | nil => simp
  | cons v args ih => cases msg <;> simp [List.flatMap_cons,slots] at ih ⊢ <;> omega

def batch (msg : Option Bits) (s : Bits) (args : List Arg) (xs : S) :=
  let rest := V.word args.length::(args.flatMap (slots msg) ++ xs)
  V.slice s::(match msg with | some m => V.slice m::rest | none => rest)

def mode (msg : Option Bits) : Op := if msg.isSome then .shared else .pairs

theorem ready (msg : Option Bits) (s : Bits) (args : List Arg) (xs : S) :
    prep (mode msg) (batch msg s args xs) =
      .ok (.many s msg args.length (args.flatMap (slots msg) ++ xs)) := by
  have h := space msg args
  cases msg <;> simp [prep,mode,batch,asBits,Bind.bind,Except.bind,checkedCount,
    -List.length_flatMap,h] at h ⊢ <;> omega

theorem many (api : API) (msg : Option Bits) (s : Bits) (args : List Arg) (xs : S)
    (hs : 768 ≤ s.length) (hm : ∀ m, msg = some m → m.length%8 = 0)
    (ok : ∀ v ∈ args, 384 ≤ v.1.length ∧ (msg = none → v.2.length % 8 = 0)) :
    act api (mode msg) (batch msg s args xs) =
      .ok (answer (args.length != 0 && api (mode msg) (args.map (adapt msg)).reverse
        (s.take 768)) xs) := by
  have kind : checking (mode msg) := by cases msg <;> simp [checking,mode]
  rw [(admit api _ _ _ kind (ready _ _ _ _)).1,eval,consume _ _ _ _ ok]
  cases msg with
  | some m =>
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,aligned,hm m rfl,cut,asBits,
      Nat.not_lt.mpr hs,mode]
  | none =>
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,cut,asBits,Nat.not_lt.mpr hs,mode]

theorem meter (msg : Option Bits) (s : Bits) (args : List Arg) (xs : S) :
    actual (mode msg) (batch msg s args xs) =
      34+(if msg.isSome then 58000+3000*args.length else 38500+22500*args.length) := by
  rw [actual,ready];cases msg <;> rfl

theorem late (api : API) (msg : Option Bits) (s : Bits) (n code : Nat) (xs : S)
    (h : gather msg n xs [] = .error code) :
    eval api (.many s msg n xs) = .error code := by rw [eval,h];rfl

theorem short (api : API) (s : Bits) (xs : S) (h : s.length < 768) :
    eval api (.many s none 0 xs) = .error 9 := by
  simp [eval,gather,cut,asBits,h,Bind.bind,Except.bind]

theorem fixed (s m p : V) (xs : S) : actual .single (s::m::p::xs) = 61034 := by simp [actual,base,encode,prep,charge]

theorem agree (cpp rust : API)
    (agreement : ∀ (op : Op) (as : List Arg) (sig : Bits), cpp op as.reverse sig = rust op as sig)
    (msg : Option Bits) (s : Bits) (args : List Arg) (xs : S)
    (hs : 768 ≤ s.length) (hm : ∀ m, msg = some m → m.length%8 = 0)
    (ok : ∀ v ∈ args, 384 ≤ v.1.length ∧ (msg = none → v.2.length % 8 = 0)) :
    act cpp (mode msg) (batch msg s args xs) =
      .ok (answer (args.length != 0 && rust (mode msg) (args.map (adapt msg))
        (s.take 768)) xs) := by
  rw [many _ _ _ _ _ hs hm ok,agreement]

theorem zeroCount (api : API) (msg : Option Bits) (sig : Bits) (xs : S)
    (hs : 768 ≤ sig.length) (hm : ∀ m, msg = some m → m.length%8 = 0) :
    act api (mode msg) (batch msg sig [] xs) = .ok (.word 0::xs) := by
  rw [many _ _ _ _ _ hs hm (by simp)];rfl

theorem badMessage (api : API) (sig msg : Bits) (pk : V) (xs : S)
    (hs : 768 ≤ sig.length) (bad : msg.length % 8 ≠ 0) :
    act api .single (.slice sig::.slice msg::pk::xs) = .error 9 ∧
    actual .single (.slice sig::.slice msg::pk::xs) = 61034 := by
  refine ⟨?_,fixed _ _ _ _⟩
  simp [act,prep,eval,cut,asBits,aligned,Bind.bind,Except.bind,
    Nat.not_lt.mpr hs,bad]

#guard actual .single [] == 34
#guard actual .single [.word 0,.word 0,.word 0] == 61034
#guard actual .pairs [.word 0,.word 0] == 34

end SliceChecks

#print axioms SliceChecks.direct
#print axioms SliceChecks.whole
#print axioms SliceChecks.wire
#print axioms SliceChecks.fail
#print axioms SliceChecks.reject
#print axioms SliceChecks.admit
#print axioms SliceChecks.transfer
#print axioms SliceChecks.invalid
#print axioms SliceChecks.single
#print axioms SliceChecks.consume
#print axioms SliceChecks.space
#print axioms SliceChecks.ready
#print axioms SliceChecks.many
#print axioms SliceChecks.meter
#print axioms SliceChecks.late
#print axioms SliceChecks.short
#print axioms SliceChecks.fixed
#print axioms SliceChecks.agree
#print axioms SliceChecks.zeroCount
#print axioms SliceChecks.badMessage
