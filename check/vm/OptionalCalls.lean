namespace OptionalCalls

-- F912 and F913. Both projections consume ordinary integers and use
-- an opaque optional reply. The rust flag selects the observed validation
-- order. A disagreement records both outcomes without choosing a rule.

inductive Op where
  | four | two | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .four => [249,18]
  | .two => [249,19]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::18::xs => some (.four,xs)
  | 249::19::xs => some (.two,xs)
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
  | word (n : Int)
  | other
  deriving BEq

abbrev S := List V

abbrev Args := List Int

abbrev API := Op → Args → Option (Int × Int × Int)

def fits (x : Int) := decide (0 ≤ x ∧ x < 2^256)

def byte (x : Int) := decide (0 ≤ x ∧ x ≤ 255)

def tag (x : Int) := if x = 27 ∨ x = 28 then x-27 else x

def prep (rust : Bool) : Op → S → Except Nat (Args × S)
  | .four,.word s::.word r::.word v::.word h::xs =>
    if fits r && fits s && byte v && fits h then .ok ([h,tag v,r,s],xs) else .error 5
  | .four,.word _::.word _::.word v::.other::_ =>
    if rust || byte v then .error 7 else .error 5
  | .four,_::_::_::_::_ => .error 7
  | .two,.word t::.word k::xs =>
    if fits k && fits t then .ok ([k,t],xs) else .error 5
  | .two,_::_::_ => .error 7
  | _,_ => .error 2

def call (a : Op) := a == .four || a == .two

def output (xs : S) : Option (Int × Int × Int) → S
  | none => .word 0::xs
  | some (z,x,y) => .word (-1)::.word y::.word x::.word z::xs

def act (rust : Bool) (api : API) (a : Op) (xs : S) : Except Nat S :=
  if call a then
    match prep rust a xs with
    | .error c => .error c
    | .ok (args,t) => .ok (output t (api a args))
  else if a == .save then .ok xs else
    match xs with
    | [] => .error 2
    | _::tail => .ok tail

def base (a : Op) := 10+8*(encode a).length

def extra : Op → Nat
  | .four => 1500
  | .two => 1250
  | _ => 0

def actual (rust : Bool) (a : Op) (xs : S) := base a + match prep rust a xs with
  | .ok _ => extra a
  | .error _ => 0

abbrev Bill := Int × Nat × Nat × Bool × S

def out (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])

def run (rust : Bool) (api : API) (g : Nat) : Nat → Nat → Bool → S → List Op → Bill
  | n,t,b,xs,[] => if g < n+5 then out (n+5) t b else (0,n+5,t+1,true,xs)
  | n,t,b,xs,a::ops =>
    if g < n+base a then out (n+base a) t b else
    if g < n+actual rust a xs then out (n+actual rust a xs) t b else
    match act rust api a xs with
    | .error c => if g < n+actual rust a xs+50 then out (n+actual rust a xs+50) (t+1) b
                  else (c,n+actual rust a xs+50,t+2,b,[.word 0])
    | .ok ys =>
      run rust api g (n+actual rust a xs) (t+1) (b || a == .save) ys ops

theorem fail (rust : Bool) (api : API) (g n t c : Nat) (b : Bool) (a : Op) (ops : List Op) (xs : S)
    (h : act rust api a xs = .error c) :
    run rust api g n t b xs (a::ops) =
      if g < n+base a then out (n+base a) t b
      else if g < n+actual rust a xs then out (n+actual rust a xs) t b
      else if g < n+actual rust a xs+50 then out (n+actual rust a xs+50) (t+1) b
      else (c,n+actual rust a xs+50,t+2,b,[.word 0]) := by rw [run,h]

theorem prices : base .four + extra .four = 1526 ∧ base .two + extra .two = 1276 := by decide

theorem short (rust : Bool) (xs : S) (h : xs.length < 4) : prep rust .four xs = .error 2 := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => simp [prep]
  | _::_::_::_::_ => simp at h; omega

theorem pairShort (rust : Bool) (xs : S) (h : xs.length < 2) : prep rust .two xs = .error 2 := by
  match xs with
  | [] | [_] => simp [prep]
  | _::_::_ => simp at h; omega

theorem four (rust : Bool) (s r v h : Int) (xs : S) :
    prep rust .four (.word s::.word r::.word v::.word h::xs) =
      if fits r && fits s && byte v && fits h then .ok ([h,tag v,r,s],xs) else .error 5 := by rfl

theorem aliases : tag 27 = tag 0 ∧ tag 28 = tag 1 := by decide

theorem two (rust : Bool) (t k : Int) (xs : S) :
    prep rust .two (.word t::.word k::xs) =
      if fits k && fits t then .ok ([k,t],xs) else .error 5 := by rfl

def mixed : Op → S → Bool
  | .four,.word _::.word _::.word v::.other::_ => !byte v
  | _,_ => false

theorem splitError (s r v : Int) (xs : S) (h : byte v = false) :
    let ys := V.word s::.word r::.word v::.other::xs
    prep false .four ys = .error 5 ∧ prep true .four ys = .error 7 := by simp [prep,h]

theorem same (a : Op) (xs : S) (h : mixed a xs = false) :
    prep false a xs = prep true a xs := by
  unfold prep
  split <;> first | rfl | simp [mixed] at h; simp [h]

theorem reject (rust : Bool) (api : API) (a : Op) (xs : S) (c : Nat)
    (ha : call a = true) (h : prep rust a xs = .error c) :
    act rust api a xs = .error c ∧ actual rust a xs = base a := by simp [act,ha,h,actual]

theorem receipt (rust : Bool) (api : API) (a : Op) (xs ys : S) (u : Args)
    (ha : call a = true) (h : prep rust a xs = .ok (u,ys)) :
    act rust api a xs = .ok (match api a u with
      | none => .word 0::ys
      | some (z,x,y) => .word (-1)::.word y::.word x::.word z::ys) := by
  simp [act,ha,h]
  cases api a u <;> rfl

theorem admitted (rust : Bool) (api : API) (a : Op) (xs ys : S) (h : act rust api a xs = .ok ys) :
    actual rust a xs = base a + extra a := by
  unfold actual
  cases e : prep rust a xs with
  | ok => rfl
  | error c =>
    by_cases hc : call a = true
    · simp [act,hc,e] at h
    · cases a <;> first | rfl | contradiction

def execute (rust : Bool) (api : API) : S → List Op → Option S
  | xs,[] => some xs
  | xs,a::ops =>
    match act rust api a xs with
    | .error _ => none
    | .ok z => execute rust api z ops

theorem finish (rust : Bool) (api : API) (g n t : Nat) (b : Bool) (xs ys : S) (ops : List Op)
    (ok : execute rust api xs ops = some ys)
    (paid : n+(ops.map base).sum+(ops.map extra).sum+5 ≤ g) :
    run rust api g n t b xs ops = (0,n+(ops.map base).sum+(ops.map extra).sum+5,t+ops.length+1,true,ys) := by
  induction ops generalizing xs n t b with
  | nil =>
    simp [execute] at ok
    simp at paid
    simp [run,ok,Nat.not_lt.mpr paid]
  | cons a ops ih =>
    rw [execute] at ok
    cases h : act rust api a xs with
    | error c => simp [h] at ok
    | ok zs =>
      simp only [h] at ok
      simp only [List.map_cons,List.sum_cons,List.length_cons] at paid ⊢
      rw [run,admitted rust api a xs zs h, ite_eq_right (by omega), ite_eq_right (by omega),h]
      have recd := ih (n+(base a+extra a)) (t+1) (b || a == .save) zs ok (by omega)
      simp only [recd]
      simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem billedSplit (api : API) (s r v : Int) (xs : S) (ops : List Op)
    (g n t : Nat) (b : Bool) (h : byte v = false) (funds : n+76 ≤ g) :
    let ys := V.word s::.word r::.word v::.other::xs
    run false api g n t b ys (.four::ops) = (5,n+76,t+2,b,[.word 0]) ∧
    run true api g n t b ys (.four::ops) = (7,n+76,t+2,b,[.word 0]) := by
  have step (rust : Bool) (c : Nat)
      (he : prep rust .four (.word s::.word r::.word v::.other::xs) = .error c) :
      run rust api g n t b (.word s::.word r::.word v::.other::xs) (.four::ops) =
        (Int.ofNat c,n+76,t+2,b,[.word 0]) := by
    obtain ⟨ha,hb⟩ := reject rust api .four _ c rfl he
    rw [fail rust api g n t c b .four ops _ ha, hb]
    have base26 : base .four = 26 := rfl
    rw [base26,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  exact ⟨step false 5 (splitError s r v xs h).1,step true 7 (splitError s r v xs h).2⟩

-- Advance through the C++ projection until a conflicting call or an early stop.
-- Both models use the same caller-supplied opaque results.

def reaches (api : API) (g : Nat) : Nat → S → List Op → Bool
  | _,_,[] => false
  | n,xs,a::ops =>
    if mixed a xs then decide (n+76 ≤ g)
    else if g < n+base a ∨ g < n+actual false a xs then false
    else match act false api a xs with
      | .error _ => false
      | .ok ys => reaches api g (n+actual false a xs) ys ops

theorem split (a : Op) (xs : S) (h : mixed a xs = true) :
    a = .four ∧ prep false a xs = .error 5 ∧ prep true a xs = .error 7 := by
  unfold mixed at h
  split at h
  · simp only [Bool.not_eq_true'] at h
    simp [prep,h]
  · contradiction

theorem exactConflict (api : API) (g n t : Nat) (b : Bool) (xs : S) (ops : List Op) :
    run false api g n t b xs ops ≠ run true api g n t b xs ops ↔
      reaches api g n xs ops = true := by
  induction ops generalizing n t b xs with
  | nil => simp [run,reaches]
  | cons a ops ih =>
    rw [reaches,run,run]
    cases mix : mixed a xs with
    | true =>
      obtain ⟨rfl,l,r⟩ := split a xs mix
      obtain ⟨c,f⟩ := reject false api _ _ _ (by decide : call .four = true) l
      obtain ⟨d,u⟩ := reject true api _ _ _ (by decide : call .four = true) r
      have e : base .four = 26 := rfl
      simp only [c,d,f,u,e,ite_true]
      by_cases enough : n+76 ≤ g
      · simp [show ¬g < n+26 by omega,show ¬g < n+26+50 by omega,enough]
      · by_cases low : g < n+26
        · simp [low,enough]
        · simp [low,show g < n+26+50 by omega,enough]
    | false =>
      have paid : actual false a xs = actual true a xs := by simp only [actual,same a xs mix]
      have step : act false api a xs = act true api a xs := by simp only [act,same a xs mix]
      rw [←paid,←step]
      by_cases low : g < n+base a
      · simp [low]
      by_cases cut : g < n+actual false a xs
      · simp [low,cut]
      cases h : act false api a xs with
      | error e => simp [low,cut]
      | ok ys => simpa only [low,cut,or_self,↓reduceIte,Bool.false_eq_true] using ih (n+actual false a xs) (t+1) (b || a == .save) ys

#guard (run false (fun _ _ => none) 76 0 0 false [.word 1,.word 1,.word 256,.other] [.four]).1 == 5
#guard (run true (fun _ _ => none) 76 0 0 false [.word 1,.word 1,.word 256,.other] [.four]).1 == 7
#guard actual true .two [.word 0,.word 0] == 1276
#guard !reaches (fun _ _ => none) 75 0 [.word 1,.word 1,.word 256,.other] [.four]
#guard reaches (fun _ _ => none) 76 0 [.word 1,.word 1,.word 256,.other] [.four]
#guard reaches (fun _ _ => none) 120 0 [.word 0,.word 1,.word 1,.word (-1),.other] [.save,.drop,.four]
#guard !reaches (fun _ _ => none) 119 0 [.word 0,.word 1,.word 1,.word (-1),.other] [.save,.drop,.four]
#guard !reaches (fun _ _ => none) 5000 0 [.word 1,.other,.word 1,.word 1,.word 256,.other] [.two,.four]

end OptionalCalls

#print axioms OptionalCalls.direct
#print axioms OptionalCalls.whole
#print axioms OptionalCalls.wire
#print axioms OptionalCalls.fail
#print axioms OptionalCalls.prices
#print axioms OptionalCalls.short
#print axioms OptionalCalls.pairShort
#print axioms OptionalCalls.four
#print axioms OptionalCalls.aliases
#print axioms OptionalCalls.two
#print axioms OptionalCalls.splitError
#print axioms OptionalCalls.same
#print axioms OptionalCalls.reject
#print axioms OptionalCalls.receipt
#print axioms OptionalCalls.admitted
#print axioms OptionalCalls.finish
#print axioms OptionalCalls.billedSplit
#print axioms OptionalCalls.split
#print axioms OptionalCalls.exactConflict
