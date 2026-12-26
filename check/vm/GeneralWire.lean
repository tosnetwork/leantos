import Machine
namespace GeneralWire
open Machine.DictWire

variable {α : Type}
structure View (α : Type) where
  bits : List Bool
  refs : List α
  deriving DecidableEq

def join (s t : View α) : View α := ⟨s.bits ++ t.bits,s.refs ++ t.refs⟩
def field (root : Option α) : View α := ⟨[root.isSome],root.toList⟩
def room (s : View α) := s.bits.length ≤ 1023 ∧ s.refs.length ≤ 4
instance (s : View α) : Decidable (room s) := by unfold room; infer_instance

def put (s : View α) (r : Option α) :=
  let next := join s (field r)
  if room next then some next else none

def parse : View α → Option (Option α × View α)
  | ⟨false::bs,rs⟩ => some (none,⟨bs,rs⟩)
  | ⟨true::bs,r::rs⟩ => some (some r,⟨bs,rs⟩)
  | _ => none

def firstBit (s : View α) := (s.bits.headD false).toNat

theorem decode (r : Option α) (s : View α) :
    parse (join (field r) s) = some (r,s) := by cases r <;> rfl

theorem reconstruct (s : View α) (r : Option α) (tail : View α) :
    parse s = some (r,tail) ↔ s = join (field r) tail := by
  refine ⟨?_,fun e => e.symm ▸ decode r tail⟩
  rcases s with ⟨_|⟨_|_,bs⟩,rs⟩
  · simp [parse]
  · simp [parse]; rintro rfl rfl; rfl
  · cases rs <;> simp [parse]
    rintro rfl rfl; rfl

theorem enough (s : View α) (k : Nat) (hk : k ≠ 0) :
    (parse s).isSome = true ↔ fits k s.bits.length s.refs.length (firstBit s) := by
  rcases s with ⟨_|⟨_|_,bs⟩,rs⟩ <;> cases rs <;> simp [parse,fits,hk,firstBit,List.headD]

-- A successful wrapper reports the actual first reference and unconsumed suffix.
-- The tags distinguish preload, skip, quiet and ordinary returns.
inductive Reply (α : Type) where
  | fault (code : Nat)
  | built (s : View α)
  | skipped (count : Nat) (tail : View α)
  | wrapped (w tail : View α)
  | preWrapped (w : View α)
  | loaded (r : Option α) (tail : View α) (quiet : Bool)
  | preLoaded (r : Option α) (quiet : Bool)
  | restored (original : View α)
  | absent

def read (k : Nat) (s : View α) : Reply α :=
  match parse s with
  | none => if k = 6 then .restored s else if k = 7 then .absent else .fault 9
  | some (r,t) =>
    if k = 1 then .skipped r.toList.length t else if k = 2 then .wrapped (field r) t
    else if k = 3 then .preWrapped (field r) else if k = 4 then .loaded r t false
    else if k = 5 then .preLoaded r false else if k = 6 then .loaded r t true
    else .preLoaded r true

def write (s : View α) (r : Option α) : Reply α :=
  match put s r with
  | none => .fault 8
  | some next => .built next

def project : Reply α → Nat × List Nat
  | .fault e => (e,[0])
  | .built s => (0,[1,s.bits.length,s.refs.length,0])
  | .skipped n _ => (0,[3,1,n,0])
  | .wrapped w _ => (0,[4,1,w.refs.length,0])
  | .preWrapped w => (0,[5,1,w.refs.length,0])
  | .loaded r _ q => (0,[6,1,r.toList.length,if q then 2 else 0])
  | .preLoaded r q => (0,[7,1,r.toList.length,if q then 2 else 0])
  | .restored _ => (0,[2,0,0,1])
  | .absent => (0,[0,0,0,1])

def raw (k t n r bit b : Nat) : Nat × List Nat :=
  let e := error k t n r bit b
  (e,if e = 0 then output k t n r bit else [0])

theorem readMeaning (k : Nat) (hk : 1 ≤ k ∧ k ≤ 7) (s : View α) :
    project (read k s) = raw k 3 s.bits.length s.refs.length (firstBit s) 0 := by
  have h := enough s k (by omega)
  cases hp : parse s with
  | none =>
    have no : ¬ fits k s.bits.length s.refs.length (firstBit s) := by
      rw [←h,hp];simp
    have kn : k ≠ 0 := by omega
    simp only [raw,error,tag,kn,ite_false,no]
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [read,hp,project,output,no]
  | some pair =>
    rcases pair with ⟨r,t⟩
    have ok := h.mp (by rw [hp];rfl)
    have eq : firstBit s = r.toList.length := by
      rw [(reconstruct ..).mp hp]
      cases r <;> rfl
    have kn : k ≠ 0 := by omega
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [raw,read,hp,error,tag,ok,project,output,field] <;> simp [eq]

def inputTag (r : Option α) := if r.isSome then 3 else 2

theorem storeMeaning (s : View α) (r : Option α) :
    project (write s r) = raw 0 (inputTag r) s.bits.length s.refs.length 0 1 := by
  cases r <;> simp [write,put,room,join,field,raw,inputTag,error,output,tag,fits] <;>
    split <;> simp_all [project] <;> rename_i hx <;> rw [←hx.2] <;> simp

def meter (setup : Bool) (g : Nat) (answer : Nat × List Nat) :=
  let start := if setup then 62 else 26
  let total := start + if answer.1 = 0 then 5 else 50
  if setup && g < 18 then (14,18,[18]) else
  if setup && g < 36 then (14,36,[36]) else
  if g < start then (14,start,[start]) else
  if g < total then (14,total,[total]) else
    (answer.1,total,answer.2)

theorem cost (k t n r bit b g : Nat) :
    meter (b == 1) g (raw k t n r bit b) = run k t n r bit b g := by
  by_cases hb : b = 1 <;> by_cases he : error k t n r bit b = 0 <;>
    simp [run,meter,raw,Machine.Page.charge,hb,he] <;> grind

theorem reads (k : Nat) (hk : 1 ≤ k ∧ k ≤ 7) (s : View α) (g : Nat) :
    meter false g (project (read k s)) =
      run k 3 s.bits.length s.refs.length (firstBit s) 0 g := by
  rw [readMeaning k hk,←cost]; rfl

theorem writes (s : View α) (r : Option α) (g : Nat) :
    meter true g (project (write s r)) =
      run 0 (inputTag r) s.bits.length s.refs.length 0 1 g := by
  rw [storeMeaning,←cost]; rfl

theorem rejectedRead (k t g : Nat) (h : k ≠ 0) (ht : t ≠ 3) (n r bit : Nat) :
    run k t n r bit 0 g = meter false g (if t = 0 then (2,[0]) else (7,[0])) := by
  rw [←cost]
  by_cases e : t = 0 <;> simp [raw,error,e,h,ht]

theorem rejectedStore (t b n r g : Nat) (h : b = 0 ∨ b = 2 ∨ t = 0 ∨ t = 1) :
    run 0 t n r 0 b g = meter (b == 1) g
      (if t = 0 ∨ b = 0 then (2,[0]) else (7,[0])) := by
  rw [←cost]
  unfold raw error
  grind

def encode (xs : List (Option α)) : View α :=
  ⟨xs.map Option.isSome,xs.flatMap Option.toList⟩

theorem assoc (a b c : View α) : join (join a b) c = join a (join b c) := by
  simp [join,List.append_assoc]

theorem cons (x : Option α) (xs : List (Option α)) :
    encode (x::xs) = join (field x) (encode xs) := by simp [encode,join,field]

def many (s : View α) : List (Option α) → Option (View α)
  | [] => some s
  | x::xs => (put s x).bind (fun t => many t xs)

theorem storeAll (s : View α) (valid : room s) (xs : List (Option α)) :
    many s xs = if room (join s (encode xs)) then some (join s (encode xs)) else none := by
  induction xs generalizing s with
  | nil => simp [many,join,encode,room] at *;exact valid
  | cons x xs ih =>
    rw [many,put,cons,←assoc]
    by_cases ok : room (join s (field x))
    · simp only [ok,↓reduceIte,Option.bind_some]
      exact ih _ ok
    · have bad : ¬room (join (join s (field x)) (encode xs)) := by
        simp only [room,join,List.length_append] at *
        omega
      simp [ok,bad]

def takeRoots (s : View α) : Nat → Option (List (Option α) × View α)
  | 0 => some ([],s)
  | n+1 => do
    let (r,t) ← parse s
    let (rs,v) ← takeRoots t n
    return (r::rs,v)

theorem takeAll (xs : List (Option α)) (tail : View α) :
    takeRoots (join (encode xs) tail) xs.length = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [cons,assoc,List.length_cons,takeRoots,decode]
    simp [ih]

def dropPrefix (s p : View α) := View.mk (s.bits.drop p.bits.length) (s.refs.drop p.refs.length)

theorem roundTrip (p t last : View α) (valid : room p) (xs : List (Option α))
    (ok : many p xs = some last) :
    takeRoots (join (dropPrefix last p) t) xs.length = some (xs,t) := by
  rw [storeAll p valid] at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    simpa [dropPrefix,join] using takeAll xs t
  · contradiction

theorem quietFailure (s : View α) (h : parse s = none) :
    read 6 s = .restored s ∧ read 7 s = .absent := by simp [read,h]

theorem exampleRefs : takeRoots ⟨[true,false,true,true],[42,42,7]⟩ 3 =
    some ([some 42,none,some 42],⟨[true],[7]⟩) := by decide

theorem boundaries :
    run 0 3 1022 3 0 1 66 = (14,67,[67]) ∧
    run 0 3 1022 3 0 1 67 = (0,67,[1,1023,4,0]) ∧
    run 0 3 1022 4 0 1 112 = (8,112,[0]) ∧
    run 6 3 1 0 1 0 31 = (0,31,[2,0,0,1]) ∧
    run 4 3 1 0 1 0 75 = (14,76,[76]) ∧
    run 4 3 1 0 1 0 76 = (9,76,[0]) := by decide
#print axioms decode
#print axioms reconstruct
#print axioms enough
#print axioms readMeaning
#print axioms storeMeaning
#print axioms cost
#print axioms reads
#print axioms writes
#print axioms rejectedRead
#print axioms rejectedStore
#print axioms assoc
#print axioms cons
#print axioms storeAll
#print axioms takeAll
#print axioms roundTrip
#print axioms quietFailure
#print axioms exampleRefs
#print axioms boundaries
end GeneralWire

namespace GeneralWire.Driver
open GeneralWire
def evaluate (k t n r bit b g : Nat) :=
  let s : View Nat := ⟨(List.replicate n (bit == 1)),List.range r⟩
  if k == 0 then
    if b == 1 && t >= 2 then meter true g (project (write s (if t == 2 then none else some 7)))
    else meter (b == 1) g (if t == 0 || b == 0 then (2,[0]) else (7,[0]))
  else if t == 3 then meter false g (project (read k s))
  else meter false g (if t == 0 then (2,[0]) else (7,[0]))

open GeneralWire Machine.DictWire

def admitted (k t n r bit b g : Nat) : Bool :=
  !(k > 7 || t > 3 || n > 1023 || r > 4 || bit > 1 || b > 2 || g > 200 ||
        (k ≠ 0 && b ≠ 0))

def shape (k t bit b : Nat) : Prop :=
  k ≤ 7 ∧ t ≤ 3 ∧ bit ≤ 1 ∧ b ≤ 2 ∧ (k ≠ 0 → b = 0)

theorem guard (k t n r bit b g : Nat) : admitted k t n r bit b g = true ↔
    shape k t bit b ∧ n ≤ 1023 ∧ r ≤ 4 ∧ g ≤ 200 := by
  simp [admitted,shape] <;> omega

theorem storeBit (t n r bit b g : Nat) :
    run 0 t n r bit b g = run 0 t n r 0 b g := by
  simp [run,output,error,tag]

theorem emptyInput (k r bit g : Nat) (pos : k ≠ 0) :
    run k 3 0 r bit 0 g = run k 3 0 r 0 0 g := by
  simp [run,output,error,tag,fits,pos]

theorem storeCase (t n r bit b g : Nat) (hb : b ≤ 2) :
    evaluate 0 t n r bit b g = run 0 t n r bit b g := by
  by_cases good : b = 1 ∧ 2 ≤ t
  · obtain ⟨rfl,h⟩ := good
    rw [storeBit]
    have : t = 2 ∨ 3 ≤ t := by omega
    rcases this with rfl|hi
    · simp [evaluate,writes,inputTag]
    · have ne : t ≠ 2 := by omega
      simp [evaluate,writes,inputTag,h,ne]
      simp [run,error,tag,output,show t ≠ 0 by omega,show t ≠ 1 by omega,ne]
  · rw [storeBit,rejectedStore t b n r g (by omega)]
    simp [evaluate,good]

theorem readCase (k t n r bit g : Nat) (hk : 1 ≤ k ∧ k ≤ 7) (hb : bit ≤ 1) :
    evaluate k t n r bit 0 g = run k t n r bit 0 g := by
  have nz : k ≠ 0 := by omega
  by_cases typed : t = 3
  · subst t
    simp [evaluate,nz,reads k hk]
    cases n with
    | zero => simpa [firstBit] using (emptyInput k r bit g nz).symm
    | succ n =>
      have : bit = 0 ∨ bit = 1 := by omega
      rcases this with rfl|rfl <;> simp [firstBit,List.replicate_succ,List.headD]
  · rw [rejectedRead k t g nz typed]
    simp [evaluate,nz,typed]

theorem relaxed (k t n r bit b g : Nat) (hk : k ≤ 7) (hi : bit ≤ 1) (hb : b ≤ 2) (cond : k ≠ 0 → b = 0) :
    evaluate k t n r bit b g = run k t n r bit b g := by
  by_cases zero : k = 0
  · subst k; exact storeCase _ _ _ _ _ _ hb
  · rw [cond zero]
    exact readCase _ _ _ _ _ _ ⟨by omega,hk⟩ hi

theorem all (k t n r bit b g : Nat) (h : shape k t bit b) :
    evaluate k t n r bit b g = run k t n r bit b g :=
  relaxed _ _ _ _ _ _ _ h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem exactDriver (k t n r bit b g : Nat) (h : admitted k t n r bit b g) :
    evaluate k t n r bit b g = run k t n r bit b g :=
  all k t n r bit b g ((guard ..).mp h).1

def verdict (k t n r bit b : Nat) :=
  if t = 0 ∨ k = 0 ∧ b = 0 then 2
  else if k = 0 then
    if t = 1 ∨ b = 2 then 7
    else if n ≥ 1023 ∨ r + (if t = 2 then 0 else 1) > 4 then 8 else 0
  else if t ≠ 3 then 7
  else if k < 6 ∧ (n = 0 ∨ r < bit) then 9 else 0

theorem classify (k t n r bit b : Nat) :
    error k t n r bit b = verdict k t n r bit b := by
  by_cases e : k = 0 <;> simp [error,tag,fits,verdict,e] <;> grind

theorem codes (k t n r bit b : Nat) :
    let e := verdict k t n r bit b
    e = 0 ∨ e = 2 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by
  simp only [verdict]; grind

def bill (b e : Nat) := (if b = 1 then 62 else 26) + (if e = 0 then 5 else 50)

def cutoff (b g e : Nat) :=
  if b = 1 ∧ g < 18 then 18
  else if b = 1 ∧ g < 36 then 36
  else if g < (if b = 1 then 62 else 26) then (if b = 1 then 62 else 26)
  else bill b e

theorem charges (b e g : Nat) (xs : List Nat) :
    meter (b == 1) g (e,xs) =
      if g < bill b e then (14,cutoff b g e,[cutoff b g e]) else (e,bill b e,xs) := by
  by_cases hb : b = 1 <;> by_cases he : e = 0 <;>
    simp [meter,cutoff,bill,hb,he] <;> grind

theorem execution (k t n r bit b g : Nat) (h : shape k t bit b) :
    let e := verdict k t n r bit b
    evaluate k t n r bit b g =
      if g < bill b e then (14,cutoff b g e,[cutoff b g e])
      else (e,bill b e,if e = 0 then output k t n r bit else [0]) := by
  rw [all _ _ _ _ _ _ _ h, ←cost,raw,classify,charges]

theorem outOfGas (k t n r bit b g : Nat) (h : shape k t bit b) :
    (evaluate k t n r bit b g).1 = 14 ↔ g < bill b (verdict k t n r bit b) := by
  rw [execution _ _ _ _ _ _ _ h]
  have hv := codes k t n r bit b
  split <;> simp <;> omega

theorem validBoundary :
    admitted 7 3 0 0 1 0 31 ∧ evaluate 7 3 0 0 1 0 31 = (0,31,[0,0,0,1]) ∧
    evaluate 0 0 0 0 1 1 17 = (14,18,[18]) ∧
    evaluate 0 0 0 0 1 1 18 = (14,36,[36]) ∧
    evaluate 0 0 0 0 1 1 36 = (14,62,[62]) ∧
    evaluate 0 0 0 0 1 1 62 = (14,112,[112]) ∧
    evaluate 0 0 0 0 1 1 112 = (2,112,[0]) := by decide

-- The four remaining restrictions are independently significant in the unrestricted model.
theorem outside :
    evaluate 8 3 1 1 1 0 31 ≠ run 8 3 1 1 1 0 31 ∧
    evaluate 6 3 1 0 2 0 31 ≠ run 6 3 1 0 2 0 31 ∧
    evaluate 0 2 0 0 0 3 112 ≠ run 0 2 0 0 0 3 112 ∧
    evaluate 1 3 1 0 0 1 31 ≠ run 1 3 1 0 0 1 31 := by decide
#print axioms guard
#print axioms storeBit
#print axioms emptyInput
#print axioms storeCase
#print axioms readCase
#print axioms relaxed
#print axioms all
#print axioms exactDriver
#print axioms classify
#print axioms codes
#print axioms charges
#print axioms execution
#print axioms outOfGas
#print axioms validBoundary
#print axioms outside

end GeneralWire.Driver

namespace GeneralWire.Examples
open GeneralWire.Driver

theorem setup : admitted 0 2 0 0 0 1 61 ∧
    evaluate 0 2 0 0 0 1 61 = (14,62,[62]) ∧
    evaluate 0 2 0 0 0 1 61 ≠ (14,66,[66]) := by decide

theorem priority : admitted 0 0 0 0 0 2 76 ∧
    evaluate 0 0 0 0 0 2 76 = (2,76,[0]) ∧
    evaluate 0 0 0 0 0 2 76 ≠ (7,76,[0]) := by decide

theorem short : admitted 6 3 1 0 1 0 76 ∧
    evaluate 6 3 1 0 1 0 76 = (0,31,[2,0,0,1]) ∧
    evaluate 6 3 1 0 1 0 76 ≠ (9,76,[0]) := by decide

#print axioms setup
#print axioms priority
#print axioms short
end GeneralWire.Examples
