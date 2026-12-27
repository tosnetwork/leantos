import DigestInput

namespace DigestStack

-- Evaluate a byte-aligned program in a single ordinary code cell.
-- The stack head is the top. Materialized slices and builders share an
-- opaque interface. The model assumes cell materialization succeeds.

inductive Op where
  | cell | slice | bytes | builder | newc | store | drop | save
  deriving DecidableEq

def encode : Op → List Nat
  | .cell => [249,0]
  | .slice => [249,1]
  | .bytes => [249,2]
  | .builder => [249,22]
  | .newc => [200]
  | .store => [206]
  | .drop => [48]
  | .save => [248,15]

def read : List Nat → Option (Op × List Nat)
  | 249::0::xs => some (.cell,xs)
  | 249::1::xs => some (.slice,xs)
  | 249::2::xs => some (.bytes,xs)
  | 249::22::xs => some (.builder,xs)
  | 200::xs => some (.newc,xs)
  | 206::xs => some (.store,xs)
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
-- Bits and ordered references are inputs. Returned words are opaque.

structure Body where
  bits : List Bool
  refs : List Nat

structure API where
  cell : Nat → Nat
  material : Body → Nat
  bytes : List Bool → Nat

inductive V where
  | cell (id : Nat) | slice (b : Body) | builder (b : Body)
  | word (n : Nat) | other

abbrev S := List V

def room (x : Body) := x.bits.length ≤ 1023 ∧ x.refs.length ≤ 4

instance (x : Body) : Decidable (room x) := by unfold room;infer_instance

def append (x y : Body) : Body := ⟨x.bits++y.bits,x.refs++y.refs⟩

def act (api : API) : Op → S → Except Nat S
  | .newc,xs => .ok (.builder ⟨[],[]⟩::xs)
  | .save,xs => .ok xs
  | _,[] => .error 2
  | .drop,_::xs => .ok xs
  | .store,[_] => .error 2
  | .store,.builder x::.slice y::xs =>
    if room (append x y) then .ok (.builder (append x y)::xs) else .error 8
  | .cell,.cell i::xs => .ok (.word (api.cell i)::xs)
  | .slice,.slice b::xs | .builder,.builder b::xs => .ok (.word (api.material b)::xs)
  | .bytes,.slice b::xs => if b.bits.length % 8 = 0 then .ok (.word (api.bytes b.bits)::xs) else .error 9
  | _,_ => .error 7

def base (a : Op) := 10+8*(encode a).length

def fee (a : Op) := base a + if a = .slice then 500 else 0

abbrev Bill := Int × Nat × Nat × Bool × S

def out (n t : Nat) (b : Bool) : Bill := (-14,n,t+2,b,[.word n])

def run (api : API) (g : Nat) : Nat → Nat → Bool → S → List Op → Bill
  | n,t,b,xs,[] => if g < n+5 then out (n+5) t b else (0,n+5,t+1,true,xs)
  | n,t,b,xs,a::ops =>
    if g < n+base a then out (n+base a) t b else
    match act api a xs with
    | .error c => if g < n+base a+50 then out (n+base a+50) (t+1) b
                  else (c,n+base a+50,t+2,b,[.word 0])
    | .ok ys => if g < n+fee a then out (n+fee a) t b else
      run api g (n+fee a) (t+1) (b || a == .save) ys ops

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
      rw [show total (a::ops) = fee a+total ops by rfl] at ok ⊢
      rw [List.cons_append,run,ite_eq_right (by have := ge a;omega),r]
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
      rw [show total (a::ops) = fee a+total ops by rfl] at low
      rw [List.cons_append,run]
      split
      next high => exact ⟨_,_,high,rfl,rfl,rfl⟩
      rw [r]
      simp only
      split
      next high => exact ⟨_,_,high,rfl,rfl,rfl⟩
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
      else if g < n+base a+50 then out (n+base a+50) (t+1) b
      else (c,n+base a+50,t+2,b,[.word 0]) := by rw [run,h]

def code : Nat → List Op
  | 4 => [.cell]
  | 5 => [.slice]
  | 6 => [.bytes]
  | _ => [.newc,.store,.builder]

theorem body (api : API) (x : Body) (xs : S) (ok : room x) :
    follow api (.slice x::xs) (code 8) = some (.word (api.material x)::xs) := by
  simp [follow,act,code,append,ok]

theorem sameValue (api : API) (x : Body) (xs : S) (ok : room x) :
    follow api (.slice x::xs) (code 5) = follow api (.slice x::xs) (code 8) ∧
    total (code 5) = total (code 8)+464 := by
  rw [body _ _ _ ok];exact ⟨rfl,rfl⟩

theorem aligned (api : API) (x : Body) (xs : S) :
    act api .bytes (.slice x::xs) =
      if x.bits.length%8=0 then .ok (.word (api.bytes x.bits)::xs) else .error 9 := by rfl

theorem cellValue (api : API) (i : Nat) (xs : S) :
    follow api (.cell i::xs) (code 4) = some (.word (api.cell i)::xs) := by rfl

theorem chargeLink (chunks : List DigestInput.Chunk) (bits : Nat) :
    DigestInput.charges 4 0 false chunks = (0,[fee .cell,5]) ∧
    DigestInput.charges 5 0 false chunks = (0,[base .slice,fee .slice-base .slice,5]) ∧
    DigestInput.charges 8 0 false chunks = (0,[fee .newc,fee .store,fee .builder,5]) ∧
    DigestInput.charges 6 0 (decide (bits%8 ≠ 0)) chunks =
      if bits%8=0 then (0,[fee .bytes,5]) else (9,[base .bytes,50]) :=
  ⟨rfl,rfl,rfl,DigestInput.alignment bits chunks⟩

theorem shortcut (api : API) (x : Body) (xs : S) (ok : room x) (n g t : Nat) (b : Bool) (a : n ≤ g) :
    ((run api g n t b (.slice x::xs) (code 8)).1 = 0 ∧
     (run api g n t b (.slice x::xs) (code 5)).1 ≠ 0) ↔
    n+67 ≤ g ∧ g < n+531 := by
  have p := body api x xs ok
  have q := (sameValue api x xs ok).1.trans p
  rw [threshold _ _ _ _ _ _ _ _ p a,ne_eq,threshold _ _ _ _ _ _ _ _ q a]
  rw [show total (code 8) = 62 by rfl, show total (code 5) = 526 by rfl]
  omega

theorem wrong (api : API) (w : Nat) (xs : S) (a : Op)
    (ha : a = .cell ∨ a = .slice ∨ a = .bytes ∨ a = .builder) :
    act api a [] = .error 2 ∧ act api a (.word w::xs) = .error 7 := by
  rcases ha with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem afterSave (api : API) (g n t : Nat) (b : Bool) (x : Body) (xs : S) (tail : List Op)
    (part : x.bits.length%8 ≠ 0) (ok : n+102 ≤ g) :
    run api g n t b (.slice x::xs) (.save::.bytes::tail) =
      (9,n+102,t+3,true,[.word 0]) := by
  simp [run,act,part,base,fee,encode,Nat.add_assoc]
  (repeat' split) <;> first | rfl | omega

structure Call where
  k : Nat
  val : V
  result : Nat

def legal (api : API) (a : Call) :=
  follow api [a.val] (code a.k) = some [.word a.result] ∧ 4 ≤ a.k ∧ a.k ≤ 8 ∧ a.k ≠ 7

def blocks (calls : List Call) := calls.flatMap fun a => code a.k ++ [.drop]

theorem frame (api : API) (a : Call) (xs : S) (ops : List Op) (h : legal api a) :
    follow api (a.val::xs) (code a.k ++ .drop::ops) = follow api xs ops := by
  obtain ⟨v,h1,h2,h3⟩ := h
  have hk : a.k = 4 ∨ a.k = 5 ∨ a.k = 6 ∨ a.k = 8 := by omega
  rcases hk with p|p|p|p <;> cases hv : a.val <;> simp [hv,p,code,follow,act,append] at v ⊢
  all_goals rename_i b;by_cases z : b.bits.length % 8 = 0 <;> by_cases r : room b <;> simp_all

theorem group (api : API) (calls : List Call) (xs : S) (ok : ∀ c ∈ calls, legal api c) :
    follow api (calls.map Call.val ++ xs) (blocks calls) = some xs := by
  induction calls with
  | nil => rfl
  | cons a rest ih =>
    simp only [blocks,List.flatMap_cons,List.map_cons,List.cons_append,List.append_assoc]
    rw [frame _ _ _ _ (ok a (by simp))]
    exact ih (fun x hx => ok x (by simp [hx]))

theorem batch (api : API) (calls : List Call) (tail : List Op) (xs : S) (g n t : Nat)
    (h : ∀ c ∈ calls, legal api c) (ok : n+26+total (blocks calls) ≤ g) :
    run api g n t false (calls.map Call.val ++ xs) (.save::(blocks calls ++ tail)) =
      run api g (n+26+total (blocks calls)) (t+1+(blocks calls).length) true xs tail := by
  simp [run,act,base,fee,encode,show ¬ g < n+26 by omega]
  exact success _ _ _ _ _ _ _ _ _ (group api calls xs h) ok

theorem overflow (api : API) (x y : Body) (xs : S)
    (h : 1023 < x.bits.length + y.bits.length ∨ 4 < x.refs.length + y.refs.length) :
    act api .store (.builder x::.slice y::xs) = .error 8 := by
  simp [act,room,append];omega

#guard total [.slice] == 526
#guard total [.newc,.store,.builder] == 62

end DigestStack

#print axioms DigestStack.direct
#print axioms DigestStack.whole
#print axioms DigestStack.wire
#print axioms DigestStack.ge
#print axioms DigestStack.success
#print axioms DigestStack.partialRun
#print axioms DigestStack.threshold
#print axioms DigestStack.fail
#print axioms DigestStack.body
#print axioms DigestStack.sameValue
#print axioms DigestStack.aligned
#print axioms DigestStack.cellValue
#print axioms DigestStack.chargeLink
#print axioms DigestStack.shortcut
#print axioms DigestStack.wrong
#print axioms DigestStack.afterSave
#print axioms DigestStack.frame
#print axioms DigestStack.group
#print axioms DigestStack.batch
#print axioms DigestStack.overflow
