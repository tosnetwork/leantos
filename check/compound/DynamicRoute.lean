import DynamicCommand

namespace DynamicRoute
open Machine.Dynamic

-- Input stack entries and the index representation used by the VM projection.
inductive Item where
  | null
  | num (i : Int)

def index : Item → Nat
  | .null => 2147483646
  | .num i => if 0 ≤ i ∧ i < 2^30 then i.toNat else 2^30

structure Args where
  xs : List Item
  x : Nat
  y : Nat
  missing : Nat

def read (op : Nat) (xs : List Item) : Args :=
  if op = 104 then ⟨xs,0,0,0⟩
  else if op = 99 ∨ op = 100 then match xs with
    | y::x::ys => ⟨ys,index x,index y,0⟩
    | _ => ⟨[],0,0,1⟩
  else match xs with
    | x::ys => ⟨ys,index x,0,0⟩
    | [] => ⟨[],0,0,1⟩

def err (o : Nat) (r : Args) := fault o r.xs.length r.x r.y r.missing

def extra (o : Nat) (r : Args) :=
  if err o r ≠ 0 then 0
  else if o = 99 ∧ r.x > 0 ∧ r.y > 0 then r.x+r.y-255
  else if o = 97 ∨ o = 98 ∨ o = 100 ∨ (o = 106 ∧ r.x < r.xs.length) then r.x-255
  else 0

def argument (x : Nat) : Item :=
  if x = 2147483646 then .null else .num (if x = 2147483647 then -1 else ↑x)

def data (n : Nat) : List Item := (List.range n).map fun (i : Nat) => .num (↑i)

def bottom (op n x y m : Nat) :=
  (data n).reverse ++
  (if op ≠ 104 ∧ m ≠ 1 then [argument x] else []) ++
  (if (op = 99 ∨ op = 100) ∧ m = 0 then [argument y] else [])

def arity (op : Nat) := if op = 104 then 0 else if op = 99 ∨ op = 100 then 2 else 1

-- Missing operands must reflect the actual stack length after packing.
def compatible (op n m : Nat) : Prop :=
  op = 104 ∨ m = 0 ∨
  (if op = 99 ∨ op = 100 then (if m = 1 then n ≤ 1 else n = 0) else m = 1 ∧ n = 0)

theorem domain (op n x y m : Nat) :
    compatible op n m ↔
    ((bottom op n x y m).length < arity op ↔ op ≠ 104 ∧ m ≠ 0) := by
  simp only [compatible,bottom,arity,List.length_append,List.length_reverse,data,
    List.length_map,List.length_range]
  repeat' first | omega | split | simp only [List.length_nil,List.length_cons]

def args (op n x y m : Nat) := read op (bottom op n x y m).reverse

theorem actual (op n x y m : Nat) (h : compatible op n m) :
    args op n x y m =
      if op = 104 then ⟨data n,0,0,0⟩
      else if m ≠ 0 then ⟨[],0,0,1⟩
      else ⟨data n,index (argument x),if op = 99 ∨ op = 100 then index (argument y) else 0,0⟩ := by
  unfold compatible at h
  by_cases d : op = 104
  · subst op; simp [args,read,bottom]
  by_cases z : m = 0
  · subst m; by_cases p : op = 99 ∨ op = 100 <;> simp [args,read,bottom,d,p]
  by_cases p : op = 99 ∨ op = 100
  · by_cases t : m = 1
    · have e : n = 0 ∨ n = 1 := by simp [d,p,t] at h;omega
      rcases e with rfl|rfl <;> simp [args,bottom,read,data,p,d,t]
    · have e : n = 0 := by simpa [d,z,p,t] using h
      subst n; simp [args,bottom,read,data,p,d,t,z]
  · have e : m = 1 ∧ n = 0 := by simpa [d,z,p] using h
    rw [e.1,e.2];simp [args,read,bottom,data,d,p]

theorem code (x : Nat) :
    operand (index (argument x)) = operand x ∧
    (operand x = 0 → index (argument x) = x) := by
  unfold argument
  split
  · subst x;decide
  split
  · subst x;decide
  rw [index]
  by_cases h : x < 2^30
  · rw [ite_eq_left (by omega),Int.toNat_natCast];simp
  rw [ite_eq_right (by omega)]
  unfold operand
  repeat' first | omega | split

theorem bounded (o n x y m : Nat) (h : compatible o n m) (d : n ≤ 255) :
    extra o (args o n x y m) = 0 := by
  have size : (args o n x y m).xs.length ≤ 255 := by
    rw [actual o n x y m h]
    split
    · simpa [data] using d
    split
    · exact Nat.zero_le _
    · simpa [data] using d
  generalize args o n x y m = a at size ⊢
  unfold extra
  split
  · rfl
  next ok =>
    have k := enough o a.xs.length a.x a.y a.missing (show err o a = 0 from by exact Decidable.byContradiction ok)
    unfold need at k
    repeat' first | omega | split at k | split

theorem unary (o n x y y' g : Nat) (h : ¬(o = 99 ∨ o = 100)) :
    run o n x y 0 g = run o n x y' 0 g := by
  have hf : fault o n x y 0 = fault o n x y' 0 := by simp [fault,need,h]
  have hs : slot o n x y = slot o n x y' := by
    funext j
    simp [slot,show o ≠ 99 by omega,show o ≠ 100 by omega]
  simp only [run,hf,hs]

theorem normalized (o n x y g : Nat) :
    run o n (index (argument x)) (index (argument y)) 0 g = run o n x y 0 g := by
  by_cases d : o = 104
  · subst o;simp [run,fault,width];rfl
  by_cases f : operand x = 0
  · rw [(code x).2 f]
    by_cases p : o = 99 ∨ o = 100
    · by_cases z : operand y = 0
      · rw [(code y).2 z]
      · simp [run,fault,p,d,(code y).1,z]
    · exact unary _ _ _ _ _ _ p
  by_cases p : (o = 99 ∨ o = 100) ∧ operand y ≠ 0
  · simp [run,fault,d,(code y).1,p.1,p.2]
  · simp [run,fault,d,(code x).1,(code y).1,p,f]

def observed (o n x y m g : Nat) :=
  let a := args o n x y m
  run o a.xs.length a.x a.y a.missing g

theorem model (o n x y m g : Nat) (h : compatible o n m) :
    observed o n x y m g = run o n x y m g := by
  unfold observed
  rw [actual _ _ _ _ _ h]
  by_cases d : o = 104
  · subst o;simp [run,fault,width,data];rfl
  by_cases z : m = 0
  · subst m
    by_cases p : o = 99 ∨ o = 100
    · simpa [d,data,p] using normalized o n x y g
    · simp [d,data,p]
      exact (unary _ _ _ _ _ _ p).trans (normalized o n x y g)
  · simp [d,z,run,fault]

theorem route (o n x y m g : Nat) (s : supported o) (h : compatible o n m) :
    DynamicCommand.receipt o n x y m g = observed o n x y m g := by
  rw [model _ _ _ _ _ _ h,DynamicCommand.receiptExact _ _ _ _ _ _ s]

theorem selector (i : Nat) :
    768 ≤ i ∧ i < 1024 ∧ supported (i-768) ↔
    864 ≤ i ∧ i ≤ 875 ∧ i ≠ 870 := by
  unfold supported;omega

theorem retained (k i n x y m g : Nat) (lo : 864 ≤ i) (hi : i ≤ 875) (notTuck : i ≠ 870)
    (h : compatible (i%256) n m) (depth : n ≤ 255)
    (hx : x < 2^32) (hy : y < 2^32) (hm : m < 2^32) (hg : g < 2^32)
    (fit : k*1000+256 < 2^64) (xs : List Nat) :
    extra (i%256) (args (i%256) n x y m) = 0 ∧
    DynamicCommand.stream true (k::i::n::x::y::m::g::xs) =
      ((DynamicCommand.stream false xs).1,
       Compound.wire k (observed (i%256) n x y m g) ++ (DynamicCommand.stream false xs).2) := by
  have ok := ((selector i).mpr ⟨lo,hi,notTuck⟩).2.2
  have eq : i%256 = i-768 := by omega
  have hi' : i-768+768 = i := by omega
  refine ⟨bounded _ _ _ _ _ h depth,?_⟩
  rw [model _ _ _ _ _ _ h,eq]
  simpa only [hi'] using DynamicCommand.retained k _ n x y m g ok depth hx hy hm hg fit xs

theorem tags (o n x y m g : Nat) (h : compatible o n m)
    (success : (observed o n x y m g).1 = 0) :
    (args o n x y m).xs = data n := by
  rw [actual _ _ _ _ _ h]
  have good := (Machine.Dynamic.success o n x y m g).mp ((model _ _ _ _ _ _ h).symm ▸ success)
  have e := (ready o n x y m).mp good.1
  split <;> first | rfl | split <;> first | rfl | omega

def lookup (xs : List Item) (j : Nat) : Item := xs[j]?.getD (.num xs.length)

theorem payload (o n x y m g j : Nat) (h : compatible o n m)
    (success : (observed o n x y m g).1 = 0) (i : j < width o n x) :
    lookup (args o n x y m).xs (slot o n x y j) = .num (slot o n x y j : Nat) := by
  rw [tags _ _ _ _ _ _ h success]
  rw [model _ _ _ _ _ _ h] at success
  have ok := (Machine.Dynamic.success _ _ _ _ _ _).mp success
  rcases within o n x y j (enough _ _ _ _ _ ok.1) i with a | ⟨_,_,a⟩
  · simp [lookup,data,List.getElem?_range a]
  · simp [lookup,data,a]

-- On success, restore the original position tags, including synthesized DEPTH.
def restored (o n x y m g : Nat) : Compound.Receipt :=
  let r := observed o n x y m g
  let slots := (args o n x y m).xs
  (r.1,r.2.1,if r.1 = 0 then r.2.2.map (fun j => match lookup slots j with
    | .num v => v.toNat
    | _ => 999) else r.2.2)

theorem full (o n x y m g : Nat) (h : compatible o n m) :
    restored o n x y m g = observed o n x y m g := by
  unfold restored
  dsimp only
  split
  · rename_i succ
    have s := succ
    rw [model _ _ _ _ _ _ h] at s
    rw [model _ _ _ _ _ _ h,succeeded _ _ _ _ _ _ s]
    simp only [Machine.Dynamic.tags,List.map_map]
    congr 2
    apply List.map_congr_left
    intro i hi
    simp [payload o n x y m g i h succ (List.mem_range.mp hi)]
  · rfl

theorem linked (k i n x y m g : Nat) (lo : 864 ≤ i) (hi : i ≤ 875) (notTuck : i ≠ 870)
    (h : compatible (i%256) n m) (depth : n ≤ 255)
    (hx : x < 2^32) (hy : y < 2^32) (hm : m < 2^32) (hg : g < 2^32)
    (fit : k*1000+256 < 2^64) (xs : List Nat) :
    extra (i%256) (args (i%256) n x y m) = 0 ∧
    DynamicCommand.stream true (k::i::n::x::y::m::g::xs) =
      ((DynamicCommand.stream false xs).1,
       Compound.wire k (restored (i%256) n x y m g) ++ (DynamicCommand.stream false xs).2) := by
  rw [full _ _ _ _ _ _ h]
  exact retained _ _ _ _ _ _ _ lo hi notTuck h depth hx hy hm hg fit xs

#guard observed 99 0 2147483646 0 2 68 == (2,68,[0])
#guard observed 99 1 0 0 1 68 == (2,68,[0])
#guard observed 100 2 2147483647 2147483646 0 68 == (7,68,[0])
#guard observed 100 2 2147483646 2147483647 0 68 == (5,68,[0])
#guard observed 104 2 2147483646 0 2 23 == (0,23,[2,0,1])
#guard (observed 96 2 0 0 1 23).1 == 0
#guard (DynamicCommand.receipt 96 2 0 0 1 23).1 == 14
#guard (observed 96 1 0 0 2 68).1 == 0
#guard (DynamicCommand.receipt 96 1 0 0 2 68).1 == 2
end DynamicRoute
