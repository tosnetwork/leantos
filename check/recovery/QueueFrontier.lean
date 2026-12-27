import NeighborQueue

namespace NeighborQueue

-- Stacks are listed in pop order. A full key contains 96 routing bits
-- followed by the 256-bit identifier. A branch has a shorter prefix.
def fits : Tree → Nat → Prop
  | .leaf _, w => w = 352
  | .fork .., w => w < 352

def suffixKey : Tree → Nat
  | .leaf m => m.key.hash
  | .fork .. => 0

def precedes (a b : Tree) (i j : Nat) : Prop :=
  stamp a < stamp b ∨ (stamp a = stamp b ∧
    (i < j ∨ (i = j ∧ (i ≠ 352 ∨ suffixKey a ≤ suffixKey b))))

def edge (a b : Tree) : Prop :=
  ∃ i j, fits a i ∧ fits b j ∧ precedes a b i j

theorem projectOrder {a b : Tree} (h : edge a b) : leRoot a b = true := by
  obtain ⟨i,j,ha,hb,cmp⟩ := h
  cases a <;> cases b <;>
    simp [fits,precedes,suffixKey,leRoot,tie] at ha hb cmp ⊢ <;> omega

theorem stackOrder (stack : List Tree) (h : stack.Pairwise (fun a b => edge b a)) :
    Sorted stack.reverse := by
  rw [Sorted,List.pairwise_reverse]
  exact h.imp (fun x => projectOrder x)

theorem chainOrder {a b c : Tree} (ab : leRoot a b = true) (bc : leRoot b c = true) :
    leRoot a c = true := by
  simp [leRoot] at *
  omega

-- Equal-ranked elements may be inserted at any matching position.
def leftGap (xs : List Tree) (t : Tree) : Prop :=
  xs = [] ∨ ∃ init x, xs = init ++ [x] ∧ edge x t

def rightGap (t : Tree) (ys : List Tree) : Prop :=
  ys = [] ∨ ∃ y tail, ys = y :: tail ∧ edge t y

theorem leftBound {xs t} (s : Sorted xs) (h : leftGap xs t) :
    ∀ x ∈ xs, leRoot x t = true := by
  rcases h with rfl | ⟨init,last,rfl,cmp⟩
  · simp
  intro x hx
  rcases List.mem_append.mp hx with mem | eq
  · exact chainOrder ((List.pairwise_append.mp s).2.2 x mem last (by simp)) (projectOrder cmp)
  · simp only [List.mem_singleton] at eq
    exact eq.symm ▸ projectOrder cmp

theorem rightBound {ys t} (s : Sorted ys) (h : rightGap t ys) :
    ∀ y ∈ ys, leRoot t y = true := by
  rcases h with rfl | ⟨first,tail,rfl,cmp⟩
  · simp
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  · exact projectOrder cmp
  · exact chainOrder (projectOrder cmp) ((List.pairwise_cons.mp s).1 y mem)

inductive InsertAt (t : Tree) : List Tree → List Tree → Prop where
  | gap {xs ys} (left : leftGap xs t) (right : rightGap t ys) :
      InsertAt t (xs ++ ys) (xs ++ t :: ys)

theorem insertOrder {t before after} (step : InsertAt t before after) (s : Sorted before) :
    Sorted after ∧ after.Perm (t :: before) := by
  cases step with
  | gap left right =>
    obtain ⟨l,r,across⟩ := List.pairwise_append.mp s
    refine ⟨List.pairwise_append.mpr ⟨l,List.pairwise_cons.mpr ⟨rightBound r right,r⟩,?_⟩,
      List.perm_middle⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · exact leftBound l left a ha
    · exact across a ha b mem

-- No global sortedness or lower-bound premise is imposed on a later stack.
inductive Pops : List Tree → List Msg → List Tree → Prop where
  | stop {ts} : Pops ts [] ts
  | branch {k l r ts mid next ys rest}
      (left : InsertAt l ts mid) (right : InsertAt r mid next)
      (more : Pops next ys rest) : Pops (.fork k l r :: ts) ys rest
  | leaf {m ts ys rest} (more : Pops ts ys rest) :
      Pops (.leaf m :: ts) (m :: ys) rest

theorem leafFirst {m t} (cmp : leRoot (.leaf m) t = true) : ahead m t := by
  cases t <;> simp [ahead,leRoot,stamp,tie,Place.upTo] at cmp ⊢
  · exact cmp.imp_left of_decide_eq_true
  · exact of_decide_eq_true cmp

theorem frontier {ts seen rest} (steps : Pops ts seen rest)
    (s : Sorted ts) (g : ∀ t ∈ ts, Good t) :
    PartialTrace ts seen rest ∧ Sorted rest ∧ ∀ t ∈ rest, Good t := by
  induction steps with
  | stop => exact ⟨.stop,s,g⟩
  | @branch k l r ts mid next ys rest left right _ ih =>
    obtain ⟨lm,lp⟩ := insertOrder left (List.pairwise_cons.mp s).2
    obtain ⟨rn,rp⟩ := insertOrder right lm
    have p := (rp.trans (lp.cons r)).trans (List.Perm.swap l r ts)
    simp only [List.mem_cons,forall_eq_or_imp] at g
    have good : ∀ t ∈ next, Good t := by
      intro t ht
      rcases List.mem_cons.mp (p.mem_iff.mp ht) with rfl | h
      · exact g.1.2.2.1
      rcases List.mem_cons.mp h with rfl | h
      · exact g.1.2.2.2
      exact g.2 _ h
    obtain ⟨tail,inv⟩ := ih rn good
    exact ⟨.expand p tail,inv⟩
  | leaf _ ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp s
    simp only [List.mem_cons,forall_eq_or_imp] at g
    obtain ⟨tail,inv⟩ := ih sorted g.2
    exact ⟨.emit (fun t ht => leafFirst (first t ht)) (fun t ht => augOK t (g.2 t ht)) tail,inv⟩

theorem popImports {stack : List Tree} {seen rest} (steps : Pops stack.reverse seen rest)
    (order : stack.Pairwise (fun a b => edge b a))
    (good : ∀ t ∈ stack, Good t)
    (unique : ((contents stack.reverse).map Msg.key).Nodup) (c : Place)
    (law : ∀ m ∈ contents stack.reverse, legal c m) (records : List Entry)
    (accepted : early c seen (countedKeys records).length = true)
    (time : Nat → Nat) (lookup : Nat → Entry)
    (found : ∀ m ∈ seen, checked c m = true → m.got = true →
      let e := lookup m.key.hash
      e ∈ records ∧ e.key = m.key.hash ∧ e.counted = true ∧ m.key.time = time e.envelope) :
    (countedKeys records).Perm (due (contents stack.reverse)) := by
  obtain ⟨trace,s,g⟩ := frontier steps (stackOrder stack order)
    (fun t ht => good t (List.mem_reverse.mp ht))
  exact earlyImports trace s g unique c law records accepted time lookup found

#print axioms projectOrder
#print axioms stackOrder
#print axioms chainOrder
#print axioms leftBound
#print axioms rightBound
#print axioms insertOrder
#print axioms leafFirst
#print axioms frontier
#print axioms popImports

namespace Snapshot

deriving instance DecidableEq for Msg
deriving instance DecidableEq for Tree

structure Root where
  t : Tree
  w : Nat
  id : Nat
  l : Nat
  r : Nat
  ok : fits t w
  deriving DecidableEq

def compareRoots (a b : Root) : Bool :=
  stamp a.t < stamp b.t || (stamp a.t == stamp b.t &&
    (a.w < b.w || (a.w == b.w && (a.w != 352 || suffixKey a.t ≤ suffixKey b.t))))

theorem soundEdge {a b : Root} (h : compareRoots a b = true) : edge a.t b.t := by
  refine ⟨a.w,b.w,a.ok,b.ok,?_⟩
  simpa [compareRoots,precedes] using h

def trees (xs : List Root) := xs.map Root.t

def before (xs : List Root) (t : Root) : Bool :=
  match xs.reverse with
  | [] => true
  | a::_ => compareRoots a t

theorem beforeOK {xs t} (h : before xs t = true) : leftGap (trees xs) t.t := by
  unfold before at h
  cases e : xs.reverse with
  | nil =>
    left
    have eq := congrArg List.reverse e
    simp at eq
    simp [eq,trees]
  | cons x tail =>
    rw [e] at h
    refine Or.inr ⟨trees tail.reverse,x.t,?_,soundEdge (a:=x) (b:=t) h⟩
    have eq := congrArg List.reverse e
    simp at eq
    simp [eq,trees]

def after (t : Root) : List Root → Bool
  | [] => true
  | b::_ => compareRoots t b

theorem afterOK {ys t} (h : after t ys = true) : rightGap t.t (trees ys) := by
  cases ys with
  | nil => exact Or.inl rfl
  | cons y tail => exact Or.inr ⟨y.t,trees tail,rfl,soundEdge (a:=t) (b:=y) h⟩

def put (xs : List Root) (i : Nat) (t : Root) :
    Option {out : List Root // InsertAt t.t (trees xs) (trees out)} :=
  if i > xs.length then none else
  if l : before (xs.take i) t = true then
    if r : after t (xs.drop i) = true then
      some ⟨xs.take i ++ t :: xs.drop i, by
        have h := InsertAt.gap (beforeOK l) (afterOK r)
        rw [show trees xs = trees (xs.take i) ++ trees (xs.drop i) by
          unfold trees; rw [← List.map_append,List.take_append_drop]]
        simpa only [trees,List.map_append,List.map_cons] using h⟩
    else none
  else none

structure Frame where
  stack : List Root
  slots : Option (Nat × Nat)

def certify (nodes : Array Root) (xs : List Root) (slots : Option (Nat × Nat))
    (tail : List Frame) : Option {ys : List Msg // Pops (trees xs) ys []} :=
  match tail with
  | [] =>
    if e : xs = [] ∧ slots = none then some ⟨[],by rw [e.1]; exact .stop⟩ else none
  | f::fs => do
    let ⟨ys,proof⟩ ← certify nodes f.stack f.slots fs
    match e : xs with
    | [] => none
    | x::ts =>
      match et : x.t with
      | .leaf m =>
        guard slots.isNone
        if same : ts = f.stack then
          some ⟨m :: ys,by
            rw [e,trees,List.map_cons,et]
            exact .leaf ((congrArg trees same).symm ▸ proof : Pops (trees ts) ys [])⟩
        else none
      | .fork k l r =>
        let (i,j) ← slots
        guard (x.l > 0 && x.r > 0)
        let a ← nodes[x.l-1]?
        let b ← nodes[x.r-1]?
        if ea : a.t = l then
          if eb : b.t = r then
            let ⟨mid,p⟩ ← put ts i a
            let ⟨next,q⟩ ← put mid j b
            if same : next = f.stack then
              some ⟨ys,by
                rw [e,trees,List.map_cons,et,← ea,← eb]
                exact .branch p q ((congrArg trees same).symm ▸ proof : Pops (trees next) ys [])⟩
            else none
          else none
        else none

def valid : Tree → Bool
  | .leaf _ => true
  | .fork k l r => k ≤ stamp l && k ≤ stamp r && valid l && valid r

theorem sound (t : Tree) (h : valid t = true) : Good t := by
  induction t with
  | leaf => trivial
  | fork k l r il ir =>
    simp [valid] at h
    exact ⟨h.1.1.1,h.1.1.2,il h.1.2,ir h.2⟩

def orderedRoots : List Root → Bool
  | [] => true
  | a::xs => xs.all (compareRoots a) && orderedRoots xs

theorem orderOK (xs : List Root) (h : orderedRoots xs = true) : Sorted (trees xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [orderedRoots,Bool.and_eq_true,List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨?_,ih h.2⟩
    intro t ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact projectOrder (soundEdge (h.1 b hb))

def certified (nodes : Array Root) (head : Frame) (more : List Frame) :
    Option {ys : List Msg // Trace (trees head.stack) ys} := do
  if g : (trees head.stack).all valid = true then
    if s : orderedRoots head.stack = true then
      let ⟨ys,p⟩ ← certify nodes head.stack head.slots more
      have inv := frontier p (orderOK _ s) (fun t ht => sound t (List.all_eq_true.mp g t ht))
      return ⟨ys,by simpa using resume inv.1 (Trace.done)⟩
    else none
  else none

#print axioms soundEdge
#print axioms beforeOK
#print axioms afterOK
#print axioms sound
#print axioms orderOK


private def a : Root := ⟨.leaf ⟨⟨5,1⟩,false,false,false⟩,352,1,0,0,rfl⟩
private def b : Root := ⟨.leaf ⟨⟨5,2⟩,false,false,false⟩,352,2,0,0,rfl⟩
private def parent (k : Nat) : Root := ⟨.fork k a.t b.t,95,3,1,2,by simp [fits]⟩
private def frames : List Frame := [⟨[a,b],none⟩,⟨[b],none⟩,⟨[],none⟩]

#guard (certified #[a,b] ⟨[parent 5],some (0,1)⟩ frames).isSome
#guard (certified #[a,b] ⟨[parent 6],some (0,1)⟩ frames).isNone
#guard (certified #[a,b] ⟨[parent 5],some (0,0)⟩ frames).isNone
#guard (certified #[a,b] ⟨[parent 5],some (1,0)⟩ frames).isNone
#guard (certified #[a,b] ⟨[parent 5],some (0,1)⟩ frames.tail).isNone
#guard (put [a,a] 1 a).isSome
#guard (put [a] 0 (parent 5)).isSome
#guard (put [a] 1 (parent 5)).isNone

end Snapshot
end NeighborQueue
