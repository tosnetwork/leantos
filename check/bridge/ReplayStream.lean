namespace ReplayStream
open ReplayCalls (route routeExact Tokens)
open ReplaySpan (lengthFor span stableSpan)

structure Row where
  key : Nat
  op : Nat
  args : Tokens
  goodKey : key < 2^64
  known : 0 < lengthFor op
  width : args.length = span op args

def Row.tokens (r : Row) := r.key::r.op::r.args
def Row.expected (r : Row) := route false r.key r.op r.args

def next (raw : Bool) (key op : Nat) (xs : Tokens) : Option (Tokens × Tokens) := do
  let n := span op xs
  guard (key < 2^64 ∧ lengthFor op > 0 ∧ n ≤ xs.length)
  let out ← route raw key op (xs.take n)
  return (out,xs.drop n)

theorem boundary (r : Row) (suffix : Tokens) :
    next true r.key r.op (r.args ++ suffix) = r.expected.map (fun out => (out,suffix)) := by
  have stable := stableSpan r.op r.args suffix r.width
  have ok : span r.op r.args ≤ (r.args ++ suffix).length := by
    rw [←r.width,List.length_append];omega
  simp only [next,stable,guard,ok,r.goodKey,r.known,and_self,↓reduceIte]
  rw [routeExact,← r.width]
  simp [Row.expected]
  cases route false r.key r.op r.args <;> rfl

inductive End where
  | complete
  | refused
  | outside
  deriving DecidableEq,Repr
abbrev Report := End × List Tokens

def stream (raw : Bool) : Nat → Tokens → Report
  | _,[] => (.complete,[])
  | _,[_] => (.refused,[])
  | 0,_::_::_ => (.refused,[])
  | n+1,key::op::xs =>
    if lengthFor op = 0 then (.outside,[]) else
    match next raw key op xs with
    | none => (.refused,[])
    | some (out,rest) =>
      let t := stream raw n rest
      (t.1,out::t.2)

def expected : List Row → Report
  | [] => (.complete,[])
  | a::rs =>
    match a.expected with
    | none => (.refused,[])
    | some out =>
      let t := expected rs
      (t.1,out::t.2)

theorem mixed (rs : List Row) (fuel : Nat) (enough : rs.length ≤ fuel) :
    stream true fuel (rs.flatMap Row.tokens) = expected rs := by
  induction rs generalizing fuel with
  | nil => simp [stream,expected]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      simp only [List.flatMap_cons,Row.tokens,List.cons_append,stream,Nat.ne_of_gt r.known,
        ↓reduceIte,boundary,expected]
      cases r.expected <;> simp [ih n (by simpa using enough)]

theorem allTokens (fuel : Nat) (xs : Tokens) :
    stream true fuel xs = stream false fuel xs := by
  induction fuel generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a ys => cases ys <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a ys =>
      cases ys with
      | nil => rfl
      | cons b zs =>
        have p : next true = next false := by unfold next;rw [routeExact]
        rw [stream,stream,p]
        simp only [ih]

theorem short (n k op : Nat) (xs : Tokens) (h : xs.length < span op xs) :
    stream true (n+1) (k::op::xs) = (.refused,[]) := by
  have ne : lengthFor op ≠ 0 := by intro he; simp [span,he] at h
  have lt : ¬span op xs ≤ xs.length := by omega
  simp [stream,ne,next,guard,lt]
  rfl

theorem cutRow (fuel key op : Nat) (xs ys : Tokens)
    (width : (xs ++ ys).length = span op (xs ++ ys)) (tail : 0 < ys.length) :
    stream true (fuel+1) (key::op::xs) = (.refused,[]) :=
  short _ _ _ _ (ReplaySpan.truncated _ _ _ width tail)

theorem enoughFuel (rs : List Row) : rs.length ≤ (rs.flatMap Row.tokens).length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have : 2 ≤ a.tokens.length := by simp [Row.tokens]
    omega

theorem retained (rs : List Row) (tail : Tokens) (fuel : Nat) (limit : rs.length ≤ fuel)
    (ok : (expected rs).1 = .complete) :
    stream true fuel (rs.flatMap Row.tokens ++ tail) =
      let follow := stream true (fuel-rs.length) tail
      (follow.1,(expected rs).2 ++ follow.2) := by
  induction rs generalizing fuel with
  | nil => simp [expected]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at limit
    | succ n =>
      simp only [List.flatMap_cons,Row.tokens,List.cons_append,List.append_assoc,stream,
        Nat.ne_of_gt r.known,↓reduceIte,boundary,expected,List.length_cons,Nat.succ_sub_succ_eq_sub]
      cases h : r.expected <;> simp [expected,h] at ok
      simp only [Option.map_some]
      simp [ih n (by simpa using limit) ok]
-- Fix the framing shared by the two streams independently of their equality.
#guard stream true 1 [0,2041] = (.refused,[])
#guard stream true 2 [8,2025,240,5,1,31,4,2041] = (.refused,[[8,0,31]])
#guard stream true 1 [1,2041,0,0,0,0,800] = (.complete,[[1,0,76,0,0,0,32]])
#guard stream true 1 [2,2042,0,0,4000] = (.complete,[[2,0,31,0,2]])
#guard stream true 1 [3,2043,0,0,100000] = (.complete,[[3,0,61039,1,61000]])
#guard stream true 1 [4,2044,0,0,100000] = (.complete,[[4,0,3339,1,1]])
#guard stream true 1 [1,2041,0,1,0,0,800] = (.refused,[])
#guard stream true 1 [2,2042,3,2,4000] = (.refused,[])
#guard stream true 1 [3,2043,9,1,100000] = (.refused,[])
#guard stream true 1 [4,2044,0,0,33] = (.complete,[[4,14,34,34]])
#guard stream true 1 [4,2044,0,0,34] = (.refused,[])
#guard stream true 1 [4,2044,0,0,3333] = (.refused,[])
#guard stream true 1 [4,2044,0,0,3334] = (.complete,[[4,14,3339,3339]])
#guard stream true 1 [4,2044,0,2,84] = (.complete,[[4,2,84,0]])
#guard [2000,2002,2005,2006,2008,2009,2024].map lengthFor == [2,6,7,6,6,6,5]
#guard stream true 2 [1,2000,1000,2,131,255,2,2002,5,1000,2,2,0,1,1,1,1] =
  (.complete,[[1,0,31],[2,0,31,1]])
#guard stream true 1 [3,2005,1,1000,0,2,2,1,2,1,0,1,1] = (.complete,[[3,0,31,2,4,0,2,1]])
#guard stream true 1 [4,2006,96,1000,2,0,0,3,0,0,1] = (.complete,[[4,0,31,4,4,6,0,0]])
#guard stream true 1 [5,2008,4,1000,2,1,5,1,1] = (.complete,[[5,0,31,0,2,0,2,0]])
#guard stream true 1 ([6,2009,100,1000,2,0,0,1,1023,1,0] ++ List.replicate 32 0) =
  (.complete,[[6,0,31,2048]])
#guard stream true 1 [7,2024,0,1000,2,0,0] = (.complete,[[7,9,76,0]])
#guard stream true 2 [7,2024,0,1000,2,0,0,2,2002,5,1000,2,2,0,1,1,1] =
  (.refused,[[7,9,76,0]])
#guard stream true 1 [1,2000,1000,3,128,1,1] = (.refused,[])
#guard stream true 1 [5,2008,9,1000,2,1,3,0] = (.refused,[])
#guard stream true 1 ([6,2009,100,1000,2,0,0,1,1023,1,0] ++ List.replicate 31 0) =
  (.refused,[])
#guard stream true 1 ([7,2024,2,1000,2,0,0] ++ List.replicate 32 0 ++ [1]) = (.refused,[])
#guard [2015,2016,2017].map lengthFor == [5,3,4]
#guard span 2015 [0,0,0,9,2] == 71
#guard span 2016 [0,0,127] == 130
#guard span 2017 [0,0,0,4] == 8
#guard stream true 3 [1,2015,1000,2,1,9,0,17,24,2,2016,1000,1,1,136,3,2017,1000,13,2,1,1] =
  (.complete,[[1,7,76,0],[2,0,23,0],[3,0,100,7,9]])
#guard stream true 2 [2,2016,1000,1,1,136,3,2017,1000,13,2,1] = (.refused,[[2,0,23,0]])
#guard stream true 1 [1,2015,1000,2,1,9,0,17] = (.refused,[])
#guard stream true 1 [2,2016,1000,1,1,256] = (.refused,[])
#guard stream true 1 [3,2017,1000,13,2,1,7] = (.refused,[])
#guard [2001,2003,2004,2007].map lengthFor == [72,7,9,6]
#guard stream true 3 [1,2003,7,31,2,1,0,4,3,2,2004,55,1000,2,2,1,4,3,0,0,3,2007,26,31,2,5,1,5] =
  (.complete,[[1,0,31,1],[2,0,31,0,2,0,0,2,4,0,2,1],[3,0,31,0,4,0,0,4,10,0,2,1]])
#guard stream true 2 ([4,2001,0,0,0,18,3,3] ++ List.replicate 66 0 ++ [5,2010,59,131,3,8,1,0]) =
  (.complete,[[4,14,23,46],[5,0,131,2,1]])
#guard stream true 1 ([1,2001,0,0,0,1000,3,3] ++ List.replicate 65 0 ++ [1]) = (.refused,[])
#guard stream true 1 ([1,2001,3,0,0,1000,2,3] ++ List.replicate 66 0) = (.refused,[])
#guard stream true 2 [1,2003,7,31,2,1,0,4,3,2,2004,55,1000,2,2,1,4,3,0] =
  (.refused,[[1,0,31,1]])
#guard stream true 1 [3,2007,214,76,2,0,0,256] = (.complete,[[3,6,76,0]])
#guard [2010,2011,2012,2013,2014].map lengthFor == [6,7,7,39,10]
#guard stream true 3 [1,2010,59,131,3,8,1,0,2,2011,60,1000,2,20,2,3,3,3,2012,24,1000,3,0,4,0,1] =
  (.complete,[[1,0,131,2,1],[2,0,75,1],[3,0,67,0,2,1]])
#guard stream true 2 ([4,2013,0,1000,2,0,0,10,3] ++ List.replicate 32 0 ++
    [5,2014,128,1000,2,0,0,1,0,0,5,0]) =
  (.complete,[[4,0,85,0,0,0,0,0,0,0,2,2],[5,0,65,0,0,0,0,0,0,0,0,1,0]])
#guard stream true 2 [1,2010,58,125,3,8,1,1,7,2011,60,1000,2,20,2,3] =
  (.refused,[[1,14,126,252]])
#guard stream true 1 ([1,2013,0,1000,2,0,0,10] ++ List.replicate 32 0 ++ [1]) =
  (.refused,[])
#guard stream true 1 [1,2014,128,1000,2,0,0,8,0,0,5,0] = (.refused,[])
#guard stream true 1 [1,2012,16,1000,3,0,5,0,1] = (.refused,[])
#guard [2018,2019,2020].map lengthFor == [8,6,5]
#guard [2022,2023].map lengthFor == [5,5]
#guard [2021,2048].map lengthFor == [5,6]
#guard stream true 3 [1,2021,4096,0,0,3,1,9,2025,496,1,32768,49,2,2048,0,0,0,2,3,4096] =
  (.complete,[[1,0,128,100,45,9],[9,0,49,7],[2,0,428,100,51,9]])
#guard stream true 2 [3,2021,4096,3,0,0,1,4,2048,1,1,3,7,2147483647,4096] =
  (.complete,[[3,14,4100,4100],[4,14,4105,4105]])
#guard stream true 2 [1,2021,4096,0,0,3,1,2,2048,0,0,0,2,3] =
  (.refused,[[1,0,128,100,45,9]])
#guard stream true 1 [1,2021,4096,7,0,33,0] = (.refused,[])
#guard stream true 1 [2,2048,0,0,0,0,2147483648,4096] = (.refused,[])
#guard lengthFor 2025 == 4
#guard stream true 2 [9,2025,496,1,32768,49,7,2028,2,4,6,8,2,44,4096] =
  (.complete,[[9,0,49,7],[7,5,102,0]])
#guard stream true 2 [9,2025,511,0,0,76,7,2025,496,5,0,49] =
  (.refused,[[9,6,76,0]])
#guard stream true 1 [8,2025,240,5,1,31] = (.complete,[[8,0,31]])
#guard stream true 1 [8,2025,496,4,0,101] = (.complete,[[8,14,102,102]])
#guard (((List.range 15).map (2026 + ·) ++ [2045,2046,2047]).map lengthFor) ==
  [4,6,7,6,3,5,15,7,137,6,6,6,6,5,6,5,3,5]
#guard stream true 2 [23512,2028,2,4,6,8,2,44,4096,34989,2027,3,32,2,2,4,2000] =
  (.complete,[[23512,5,102,0],[34989,2,172,0]])
#guard stream true 2 [23512,2028,2,4,6,8,2,44,4096,34989,2027,3,32] =
  (.refused,[[23512,5,102,0]])
#guard stream true 1 [2^64,2046,4,65,45] = (.refused,[])
#guard stream true 2 [8,2025,240,5,1,31,4,2025] = (.refused,[[8,0,31]])
#guard stream true 2 [8,2025,240,5,1,31,4,999999] = (.outside,[[8,0,31]])
#guard stream true 1 [0,999999] = (.outside,[])
end ReplayStream
#print axioms ReplayStream.boundary
#print axioms ReplayStream.mixed
#print axioms ReplayStream.allTokens
#print axioms ReplayStream.short
#print axioms ReplayStream.cutRow
#print axioms ReplayStream.enoughFuel
#print axioms ReplayStream.retained
