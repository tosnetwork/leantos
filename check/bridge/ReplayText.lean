namespace ReplayText

open ReplayStream
open ReplaySpan (span stableSpan lengthFor)
abbrev Bytes := List Nat
abbrev Args := List Bytes

-- The wire alphabet is ASCII. No whitespace is part of an argument.
def decimal (n : Nat) : Bytes :=
  if n < 10 then [48+n] else decimal (n/10) ++ [48+n%10]
termination_by n
decreasing_by omega

def value (s : Bytes) := s.foldl (fun a b => a*10 + (b-48)) 0

theorem digits (n : Nat) : ∀ c ∈ decimal n, 48 ≤ c ∧ c < 58 := by
  rw [decimal]
  split
  · simp; omega
  · intro c h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with h|h
    · exact digits (n/10) c h
    · omega
termination_by n
decreasing_by omega

theorem readBack (n : Nat) : value (decimal n) = n := by
  rw [decimal]
  split
  · simp [value]
  · have h := readBack (n/10)
    unfold value at *
    rw [List.foldl_append,h]
    simp
    omega
termination_by n
decreasing_by omega

-- Canonical comparison deliberately excludes leading zeroes and plus signs.
def word (bits : Nat) (s : Bytes) : Option Nat :=
  let n := value s
  if n < 2^bits ∧ decimal n = s then some n else none

theorem wordIff (bits n : Nat) (s : Bytes) :
    word bits s = some n ↔ n < 2^bits ∧ decimal n = s := by
  constructor
  · unfold word
    dsimp
    split <;> simp_all
    rintro rfl
    assumption
  · rintro ⟨h,rfl⟩
    simp [word,readBack,h]

def argv (xs : List Nat) := xs.map decimal

theorem overflow (bits n : Nat) (h : 2^bits ≤ n) : word bits (decimal n) = none := by
  simp [word,readBack,Nat.not_lt.mpr h]

def fields (s : Bytes) := if s = [] then [] else s.splitOn 32

theorem separate (xs : List Nat) : fields ([32].intercalate (argv xs)) = argv xs := by
  have safe : ∀ l ∈ argv xs, 32 ∉ l := by
    intro l h e
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
    have := digits n 32 e
    omega
  cases xs with
  | nil => rfl
  | cons a xs =>
    have h : [32].intercalate (argv (a::xs)) ≠ [] := by
      cases xs <;> simp [argv,List.intercalate]
      all_goals rw [decimal]; split <;> simp
    simp only [fields,h,↓reduceIte]
    rw [List.splitOn_intercalate _ safe (by simp [argv])]

def valid (r : Row) := r.op < 2^32 ∧ ∀ x ∈ r.args, x < 2^32

def probe (s : Bytes) := (word 32 s).getD (2^32)

theorem recovered (xs : List Nat) (ok : ∀ x ∈ xs, x < 2^32) :
    (argv xs).map probe = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := (wordIff 32 x (decimal x)).mpr ⟨ok _ (by simp),rfl⟩
    rw [show argv (x::xs) = decimal x :: argv xs from rfl,List.map_cons,
        ih (fun y h => ok y (by simp [h]))]
    simp [probe,eq]

-- Future keys need not fit in 32 bits. Use a sentinel only when probing
-- span and require all consumed argument words to be below that sentinel.
def step (key op : Bytes) (xs : Args) : Option (List Nat × Args) := do
  let k ← word 64 key
  let i ← word 32 op
  let ns := xs.map probe
  let n := span i ns
  guard (lengthFor i > 0 ∧ n ≤ xs.length ∧ ∀ x ∈ ns.take n, x < 2^32)
  let out ← ReplayCalls.route true k i (ns.take n)
  return (out,xs.drop n)

theorem boundaryText (r : Row) (tail : Args) (ok : valid r) :
    step (decimal r.key) (decimal r.op) (argv r.args ++ tail) =
      r.expected.map (fun out => (out,tail)) := by
  have stable := stableSpan r.op r.args (tail.map probe) r.width
  have size : r.args.length ≤ (argv r.args ++ tail).length := by simp [argv]
  simp only [step,Option.bind_eq_bind,Option.bind,(wordIff _ _ _).mpr ⟨r.goodKey,rfl⟩,(wordIff _ _ _).mpr ⟨ok.1,rfl⟩,
    List.map_append,recovered r.args ok.2,stable,← r.width,List.take_left,r.known,size,
    true_and,guard,ReplayCalls.routeExact,Row.expected]
  have drop : (argv r.args ++ tail).drop r.args.length = tail := by
    rw [show r.args.length = (argv r.args).length by simp [argv],List.drop_left]
  rw [drop,ite_eq_left ok.2]
  cases ReplayCalls.route false r.key r.op r.args <;> rfl

def consume (emit : Nat → List Nat → List Nat) : Nat → Args → Report
  | _,[] => (.complete,[])
  | _,[_] => (.refused,[])
  | 0,_::_::_ => (.refused,[])
  | n+1,k::i::xs =>
    match step k i xs with
    | none => (.refused,[])
    | some (out,tail) =>
      let next := consume emit n tail
      (next.1,emit (probe i) out::next.2)

theorem rows (emit : Nat → List Nat → List Nat) (rs : List Row) (fuel : Nat) (ok : ∀ r ∈ rs, valid r)
    (enough : rs.length ≤ fuel) :
    consume emit fuel (argv (rs.flatMap Row.tokens)) =
      ((expected rs).1,List.zipWith emit (rs.map Row.op) (expected rs).2) := by
  induction rs generalizing fuel with
  | nil => simp [consume,argv,expected]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have h := ih n (fun x hx => ok x (by simp [hx])) (by simpa using enough)
      simp only [List.flatMap_cons,Row.tokens,List.cons_append,argv,List.map_cons,List.map_append]
      have b := boundaryText r (argv (rs.flatMap Row.tokens)) (ok r (by simp))
      unfold argv at b h
      rw [consume,b,expected]
      have e : probe (decimal r.op) = r.op := by
        simp [probe,(wordIff _ _ _).mpr ⟨(ok r (by simp)).1,rfl⟩]
      cases r.expected <;> simp [h,e]

-- The final item can be malformed. Even a nondecimal suffix cannot
-- change the rows already completed before it.
theorem retainedText (emit : Nat → List Nat → List Nat) (rs : List Row) (tail : Args)
    (fuel : Nat) (validRows : ∀ r ∈ rs, valid r) (enough : rs.length ≤ fuel)
    (ok : (expected rs).1 = .complete) :
    consume emit fuel (argv (rs.flatMap Row.tokens) ++ tail) =
      let rest := consume emit (fuel-rs.length) tail
      (rest.1,List.zipWith emit (rs.map Row.op) (expected rs).2 ++ rest.2) := by
  induction rs generalizing fuel with
  | nil => simp [argv]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have v := validRows r (by simp)
      have b := boundaryText r (argv (rs.flatMap Row.tokens) ++ tail) v
      have e : probe (decimal r.op) = r.op := by
        simp [probe,(wordIff _ _ _).mpr ⟨v.1,rfl⟩]
      cases h : r.expected with
      | none => simp [expected,h] at ok
      | some out =>
        have next := ih n (fun x hx => validRows x (by simp [hx]))
          (by simpa using enough) (by simpa [expected,h] using ok)
        unfold argv at next b
        simp only [List.flatMap_cons,Row.tokens,List.cons_append,argv,List.map_cons,
          List.map_append,List.append_assoc]
        rw [consume,b]
        simp [expected,h,next,e]

def play (emit : Nat → List Nat → List Nat) (line : Bytes) :=
  let xs := fields line
  consume emit xs.length xs

theorem numeric (emit : Nat → List Nat → List Nat) (rs : List Row) (ok : ∀ r ∈ rs, valid r) :
    let xs := rs.flatMap Row.tokens
    let obs := stream true xs.length xs
    play emit ([32].intercalate (argv xs)) =
      (obs.1,List.zipWith emit (rs.map Row.op) obs.2) := by
  simp only [play,separate]
  rw [mixed rs _ (enoughFuel rs),rows emit rs _ ok (by simpa [argv] using enoughFuel rs)]

def signed : Int → Bytes
  | .ofNat n => decimal n
  | .negSucc n => 45 :: decimal (n+1)

def stackOps := [2001,2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2024]

def line (op : Nat) (out : List Nat) : Bytes :=
  let head := argv (out.take 3)
  let data := out.drop 3
  let payload := if op ∈ stackOps then data.map (signed ∘ ReplayCells.decode) else argv data
  [32].intercalate (head ++ payload) ++ [10]

theorem stackLine (op key : Nat) (r : ReplayCells.Row)
    (h : op ∈ stackOps) :
    line op (ReplayCells.output key r) =
    [32].intercalate (argv [key,r.1,r.2.1] ++ r.2.2.map signed) ++ [10] := by
  simp [line,h,ReplayCells.output,List.map_map,Function.comp_def,ReplayCells.roundTrip]

theorem plainLine (op key code gas : Nat) (out : List Nat)
    (h : op ∉ stackOps) :
    line op (key::code::gas::out) = [32].intercalate (argv (key::code::gas::out)) ++ [10] := by
  simp [line,h,argv]

theorem printed (rs : List Row) (ok : ∀ r ∈ rs, valid r) :
    play line ([32].intercalate (argv (rs.flatMap Row.tokens))) =
      ((expected rs).1,List.zipWith line (rs.map Row.op) (expected rs).2) := by
  simpa only [mixed rs _ (enoughFuel rs)] using numeric line rs ok

#guard word 32 [48] = some 0
#guard word 32 [48,49] = none
#guard word 64 [43,49] = none
#guard word 32 [57,58] = none
#guard word 32 (decimal 4294967295) = some 4294967295
#guard word 32 (decimal 4294967296) = none
#guard word 64 (decimal 18446744073709551615) = some 18446744073709551615
#guard word 64 (decimal 18446744073709551616) = none
#guard line 2001 [1,0,12,3] = [49,32,48,32,49,50,32,45,50,10]
#guard line 2014 [1,0,12,3] = [49,32,48,32,49,50,32,51,10]
#guard play line [49,32,50,48,50,53,32,50,52,48,32,53,32,49,32,51,49] =
  (.complete,[[49,32,48,32,51,49,10]])
#guard consume line 2 (argv [1,2025,240,5,1,31,2^64,2025,240,5,1,31]) =
  (.refused,[[49,32,48,32,51,49,10]])
#guard consume line 2 (argv [1,2025,240,5,1,31,2^32,2025,240,5,1,31]) =
  (.complete,[[49,32,48,32,51,49,10],[52,50,57,52,57,54,55,50,57,54,32,48,32,51,49,10]])

end ReplayText
#print axioms ReplayText.digits
#print axioms ReplayText.readBack
#print axioms ReplayText.wordIff
#print axioms ReplayText.overflow
#print axioms ReplayText.separate
#print axioms ReplayText.recovered
#print axioms ReplayText.boundaryText
#print axioms ReplayText.rows
#print axioms ReplayText.retainedText
#print axioms ReplayText.numeric
#print axioms ReplayText.stackLine
#print axioms ReplayText.plainLine
#print axioms ReplayText.printed
