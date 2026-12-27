import Cells

-- Two-parent ordering, shared branches and two-chain placement.
namespace CellOrder
open Cells Cells.Order
def index (first last value : Nat) := if value = first then last else 0
def visit (acc : List Nat) (child : Nat) := if child ∉ acc then acc ++ [child] else acc
def discover (p : Nat) (f : Nat → Record) :=
  ((f p).refs.reverse ++ (f (1-p)).refs.reverse).foldl visit []
def finish (p : Nat) (rs : List Nat) (f : Nat → Record) : Option (List Nat × List Record) := do
  let leaves := discover p f
  if leaves.isEmpty || leaves.length > 2 then none else
    let last := if leaves.length = 2 then 1 else 0
    let par := fun i => {f i with refs := (f i).refs.map fun c => 2 + index leaves[0]! last c}
    return (rs.map (index p 1), [par (1-p),par p] ++ leaves.reverse.map f)

def program (roots : List Nat) (cs : List Record) : Option (List Nat × List Record) := do
  let p :: q :: tail := roots | none
  guard (p ≤ 1 && q == 1-p && (tail.isEmpty || tail == [p]))
  guard (cs.length == 3 || cs.length == 4)
  let f : Nat → Record := fun i => cs[i]?.getD ⟨false,false,[],[]⟩
  for (c,i) in cs.zipIdx do
    guard (!c.odd && !c.special && c.payload.length == 1)
    let low := if i < 2 then 65 else 67
    guard (c.payload[0]! == low || c.payload[0]! == low+1)
    if i%2 == 1 then guard (c.payload != (f (i-1)).payload)
    if i < 2 then
      guard (!c.refs.isEmpty && c.refs.length ≤ 4)
      guard (c.refs.all (fun j => 2 ≤ j && j < cs.length))
    else guard c.refs.isEmpty
  finish p roots f
def sizes (count n : Nat) : Prop := ¬(count < 3 ∨ count > 4 ∨ n < 2 ∨ n > 3)
def shape (i k d : Nat) : Prop :=
  ¬ (d ≠ 2 ∨ (i < 2 ∧ (k < 1 ∨ k > 4)) ∨ (i ≥ 2 ∧ k ≠ 0))
def label (i t prior : Nat) : Prop :=
  let base := if i < 2 then 65 else 67
  ¬(t < base ∨ t > base+1 ∨ (i%2=1 ∧ prior=t))
def forbidden (j count : Nat) : Prop := j < 2 ∨ j ≥ count
def wrongRoots (p q n last : Nat) : Prop :=
  p > 1 ∨ q ≠ 1-p ∨ (n = 3 ∧ last ≠ p)
theorem slot (f l v : Nat) : index f l v = reverseSlot f l v := by
  simp [index,reverseSlot,eq_comm]

def legal (ys : List Nat) := ∀ i ∈ ys, 2 ≤ i ∧ i ≤ 3

theorem full (l : Nat) (ys : List Nat) (hl : 2 ≤ l ∧ l ≤ 3) (good : legal ys) :
    ys.foldl visit [l,5-l] = [l,5-l] := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy := good y (by simp)
    have mem : y ∈ [l,5-l] := by simp; omega
    simp only [List.foldl_cons,visit,mem,not_true_eq_false,↓reduceIte]
    exact ih (fun i h => good i (by simp [h]))

theorem partialList (l : Nat) (ys : List Nat) (hl : 2 ≤ l ∧ l ≤ 3) (good : legal ys) :
    ys.foldl visit [l] = if different l ys then [l,5-l] else [l] := by
  induction ys with
  | nil => simp [different]
  | cons y ys ih =>
    have hy := good y (by simp)
    have rest : legal ys := fun i h => good i (by simp [h])
    by_cases eq : y = l
    · subst y
      simpa [visit,different] using ih rest
    · have other : y = 5-l := by omega
      rw [List.foldl_cons,show visit [l] y = [l,5-l] by simp [visit,eq];omega,full l ys hl rest]
      simp [different,eq]

theorem scan (p : Nat) (f : Nat → Record) (l : Nat) (h : (f p).refs.getLast? = some l)
    (good : legal ((f p).refs ++ (f (1-p)).refs)) :
    discover p f = if different l ((f p).refs ++ (f (1-p)).refs) then [l,5-l] else [l] := by
  have hl := good l (List.mem_append_left _ (List.mem_of_getLast? h))
  have all : legal ((f p).refs.reverse ++ (f (1-p)).refs.reverse) := by
    intro i hi
    exact good i (by simpa using hi)
  have d : different l ((f p).refs.reverse ++ (f (1-p)).refs.reverse) =
      different l ((f p).refs ++ (f (1-p)).refs) := by
    simp [different]
  unfold discover
  rw [←d]
  have e : (f p).refs.reverse.head? = some l := by simpa using h
  cases eq : (f p).refs.reverse with
  | nil => simp [eq] at e
  | cons y ys =>
    simp [eq] at e
    subst y
    rw [eq] at all
    simp only [List.cons_append,List.foldl_cons]
    rw [show visit [] l = [l] by simp [visit], partialList l (ys ++ (f (1-p)).refs.reverse) hl
      (fun i hi => all i (List.mem_cons_of_mem _ hi))]
    simp [different]

theorem finishExact (p : Nat) (rs : List Nat) (f : Nat → Record) (l : Nat)
    (h : (f p).refs.getLast? = some l)
    (good : legal ((f p).refs ++ (f (1-p)).refs)) :
    finish p rs f =
      some (rs.map (reverseSlot p 1), cells p l (different l ((f p).refs ++ (f (1-p)).refs)) f) := by
  unfold finish
  rw [scan _ _ _ h good]
  have change : index = reverseSlot := by funext i j k;exact slot i j k
  rw [change]
  cases different l ((f p).refs ++ (f (1-p)).refs) <;> rfl

theorem programExact (roots : List Nat) (cs : List Record) :
    program roots cs = reorder roots cs := by
  cases roots with
  | nil => rfl
  | cons p roots =>
    cases roots with
    | nil => rfl
    | cons q tail =>
      apply Option.ext
      intro out
      unfold program reorder
      simp only [bind,Option.bind_eq_some_iff]
      apply exists_congr
      intro _
      apply and_congr_right
      intro hp
      apply exists_congr
      intro _
      apply and_congr_right
      intro hlen
      apply exists_congr
      intro _
      apply and_congr_right
      intro hloop
      simp [guard] at hp hlen
      have ok := checked hloop (fun (c,i) => i < 2 →
          c.refs ≠ [] ∧ ∀ j ∈ c.refs, 2 ≤ j ∧ j < cs.length) (by
        intro x s e
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨_,_,_,_,h2⟩ := e
        split at h2
        · obtain ⟨_,_,h2⟩ := Option.bind_eq_some_iff.mp h2
          split at h2 <;> simp [Option.bind_eq_some_iff,guard] at h2 <;> grind
        · split at h2 <;> simp [Option.bind_eq_some_iff,guard] at h2 <;> grind)
      let f := fun (i : Nat) => cs[i]?.getD (⟨false,false,[],[]⟩ : Record)
      have targets : ∀ i, i ≤ 1 → (f i).refs ≠ [] ∧ legal (f i).refs := by
        intro i bound
        have e : cs[i]? = some (f i) := by simp [f,List.getElem?_eq_getElem (by omega : i < cs.length)]
        obtain ⟨hne,h⟩ := ok (_,i) (List.mem_zipIdx_iff_getElem?.mpr e) (by omega)
        exact ⟨hne,fun j hj => ⟨(h j hj).1,by have := (h j hj).2;omega⟩⟩
      have good : legal ((f p).refs ++ (f (1-p)).refs) := by
        intro i hi
        rcases List.mem_append.mp hi with hh|hh
        · exact (targets p hp.1).2 i hh
        · exact (targets (1-p) (by omega)).2 i hh
      have eq : q = 1-p := hp.2.1
      subst q
      cases el : (f p).refs.getLast? with
      | none => exact False.elim ((targets p hp.1).1 (List.getLast?_eq_none_iff.mp el))
      | some l =>
        rw [finishExact p _ f l el good]
        rfl

theorem ranges (count n : Nat) : sizes count n ↔
    (count=3 ∨ count=4) ∧ (n=2 ∨ n=3) := by unfold sizes; omega

theorem descriptor (i m n : Nat) (special odd : Bool) :
    shape i (special.toNat*8+m) (2*n-odd.toNat) ↔
    odd=false ∧ special=false ∧ n=1 ∧ (if i<2 then 1 ≤ m ∧ m ≤ 4 else m=0) := by
  cases odd <;> cases special <;> simp [shape] <;> (first | omega | split <;> omega)

theorem labels (i t prev : Nat) :
    label i t prev ↔
      (let low := if i < 2 then 65 else 67
       (t=low ∨ t=low+1) ∧ (i%2=1 → t ≠ prev)) := by
  unfold label
  dsimp
  split <;> omega

theorem targets (xs : List Nat) (n : Nat) :
    (¬∃ j ∈ xs, forbidden j n) ↔ xs.all (fun j => 2 ≤ j && j < n) = true := by
  simp [forbidden]

def run (raw : List Nat) : Option (List Nat) := do
  guard (raw.take 6 == [181,238,156,114,1,1])
  let (rs,cs) ← Wide.unpack raw
  let (roots,out) ← program rs cs
  return Wide.pack 1 1 roots out

theorem wireAll (raw : List Nat) : run raw = canonical raw := by
  simp only [run,programExact,canonical]

theorem verdict (raw : List Nat) : run raw = none ↔ canonical raw = none := by
  rw [wireAll]

theorem roots (p q : Nat) (tail : List Nat) (bound : tail.length ≤ 1) :
    ¬ wrongRoots p q (2+tail.length) (tail.head?.getD 0) ↔
    (p ≤ 1 && q == 1-p && (tail.isEmpty || tail == [p])) = true := by
  cases tail with
  | nil => simp [wrongRoots]
  | cons t ts =>
    have e : ts = [] := by simp at bound; exact bound
    subst ts
    simp [wrongRoots,and_assoc]

theorem oneByte (xs : List Nat) (fit : ∀ j ∈ xs, j < 256) :
    Wide.many 1 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at fit
    unfold Wide.many at *
    rw [List.flatMap_cons,ih fit.2]
    simp [Wide.emit,Nat.mod_eq_of_lt fit.1]

theorem row (t : Nat) (es : List Nat) (fit : ∀ j ∈ es, j < 256) :
    Wide.wire 1 ⟨false,false,[t],es⟩ = [es.length,2,t] ++ es := by
  simp [Wide.wire,oneByte es fit]

theorem output (rs : List Nat) (cs : List Record) (refs : ∀ j ∈ rs, j < 256)
    (count : cs.length < 256) (n : rs.length < 256)
    (len : (cs.flatMap (Wide.wire 1)).length < 256) :
    let body := cs.flatMap (Wide.wire 1)
    Wide.pack 1 1 rs cs = [181,238,156,114,1,1,cs.length,rs.length,0,
      (([181,238,156,114,1,1,cs.length,rs.length,0,0] ++ rs ++ body).length - 10 - rs.length)] ++ rs ++ body := by
  have one : ∀ v < 256, Wide.emit 1 v = [v] := by intro v hv; simp [Wide.emit,Nat.mod_eq_of_lt hv]
  simp only [Wide.pack,oneByte rs refs,one _ count,one _ n,one _ len,one 0 (by decide)]
  simp
end CellOrder

namespace CellGraphs.Share
open Cells Cells.Sharing

def packKey (b : Branch) := b.1*6 + b.2.1*3 + b.2.2
def decodeKey (k : Nat) : Branch := (k/6,k/3%2,k%3)
def push {α : Type} [BEq α] (acc : List α) (x : α) :=
  if acc.contains x then acc else acc ++ [x]
def fromBranch (b : Branch) := (children b).reverse
abbrev Seen := List Branch × List Nat
def step (s : Seen) (b : Branch) : Seen :=
  if s.1.contains b then s else (s.1 ++ [b], (fromBranch b).foldl push s.2)
def discover (xs : List Branch) := xs.reverse.foldl step ([],[])
def make (xs : List Branch) : List Record :=
  let (bs,ls) := discover xs
  let size := 1+bs.length+ls.length
  let roots := xs.map fun b => bs.length-bs.idxOf b
  let parentRow := fun (b : Branch) =>
    (⟨false,false,[65+b.1],(children b).map fun x => size-1-ls.idxOf x⟩ : Record)
  ⟨false,false,[82],roots⟩ :: (bs.reverse.map parentRow ++ ls.reverse.map leaf)
end CellGraphs.Share
namespace CellGraphs.Chain
open Cells Cells.Chains
def splitAt (a b : Nat) := if a ≥ 64 then a-64 else if a+b>63 then 0 else a-1
def dest (j k b i : Nat) :=
  if i=0 then 1+j else if j=1 then 2+k+i else if i ≤ k then 2+i else 1+b+i
def row (j k b n i : Nat) : Record :=
  let next := if i+1=n then 0 else dest j k b (i+1)
  ⟨false,false,[65+j],if next=0 then [] else [next]⟩
abbrev Entry := Nat × Record
def entries (j k b n : Nat) : List Entry :=
  (List.range n).map (fun i => (dest j k b i,row j k b n i))
def updates (a b k : Nat) : List Entry :=
  (0,⟨false,false,[82],[1,2]⟩) :: (entries 0 k b a ++ entries 1 k b b)
def write (s : Nat → Record) (e : Entry) := fun j => if j=e.1 then e.2 else s j
def make (a b : Nat) :=
  let table := (updates a b (splitAt a b)).foldl write (fun _ => ⟨false,false,[],[]⟩)
  (List.range (1+a+b)).map table
end CellGraphs.Chain
namespace CellGraphs.Share
open Cells Cells.Sharing

theorem unpack (b : Branch) (h : valid b) :
    packKey b < 12 ∧ decodeKey (packKey b) = b := fields b h

theorem inject (a b : Branch) (ha : valid a) (hb : valid b) :
    packKey a = packKey b ↔ a.1 = b.1 ∧ children a = children b := by
  rw [←content]
  exact keyEq a b ha hb

theorem fuse (xs : List Branch) :
    xs.foldl step ([],[]) =
      (xs.foldl push [], ((xs.foldl push []).flatMap fromBranch).foldl push []) := by
  rw [←List.reverse_reverse xs]
  generalize xs.reverse=ys
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons]
    rw [List.foldl_append,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,step,push]
    split <;> simp [List.foldl_append,push]

theorem mirror {α : Type} [BEq α] [LawfulBEq α] (xs acc : List α) :
    (xs.foldl push acc).reverse = xs.foldl insertFresh acc.reverse := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    simp [push,insertFresh]
    split <;> simp_all

theorem reverseSlots {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.foldl push [] = (slots xs).reverse := by
  rw [slots,←List.reverse_reverse (xs.foldl push []),mirror];rfl

theorem tables (xs : List Branch) :
    discover xs = ((branches xs).reverse,(leaves xs).reverse) := by
  simp only [discover,fuse,reverseSlots,branches,leaves]
  rfl

theorem position {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α)
    (nd : xs.Nodup) (mem : x ∈ xs) :
    xs.reverse.idxOf x + xs.idxOf x + 1 = xs.length := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  have e := List.getElem?_reverse (l:=xs) (i:=xs.length-1-xs.idxOf x) (by omega)
  rw [show xs.length-1-(xs.length-1-xs.idxOf x) = xs.idxOf x by omega,lookup _ _ mem] at e
  obtain ⟨h,hx⟩ := List.getElem?_eq_some_iff.mp e
  have rev : xs.reverse.Nodup := List.pairwise_reverse.mpr (nd.imp (fun h => Ne.symm h))
  have hi := rev.idxOf_getElem _ h
  rw [hx] at hi
  omega

theorem exactGraph (xs : List Branch) : make xs = graph xs := by
  have eqb : ∀ b ∈ xs, (branches xs).reverse.length-(branches xs).reverse.idxOf b =
      (branches xs).idxOf b + 1 := by
    intro b hb
    have h := position (branches xs) b (unique _) ((branchMem ..).mpr hb)
    rw [List.length_reverse];omega
  have eql : ∀ b ∈ branches xs, ∀ x ∈ children b,
      1+(branches xs).reverse.length+(leaves xs).reverse.length-1-(leaves xs).reverse.idxOf x =
      (leaves xs).idxOf x+(branches xs).length+1 := by
    intro b hb x hx
    have m := (leafMem xs x).mpr ⟨b,(branchMem ..).mp hb,hx⟩
    have h := position (leaves xs) x (unique _) m
    simp only [List.length_reverse];omega
  simp only [make,tables,List.reverse_reverse,graph,root]
  rw [List.map_congr_left eqb]
  congr 2
  apply List.map_congr_left
  intro b hb
  unfold parent
  rw [List.map_congr_left (eql b hb)]

end CellGraphs.Share

namespace CellGraphs.Chain
open Cells Cells.Chains
theorem cutExact (a b : Nat) : splitAt a b = cut a b := by
  unfold splitAt cut
  repeat' first | omega | split

theorem pos (k b i : Nat) : dest 0 k b i = posA k b i ∧ dest 1 k b i = posB k i := by
  simp [dest,posA,posB]

theorem rowExact (j k b n i : Nat) (h : i < n) :
    row j k b n i = item (65+j) n i (dest j k b (i+1)) := by
  have safe : dest j k b (i+1) ≠ 0 := by unfold dest;repeat' first | omega | split
  by_cases last : i+1=n
  · simp [row,item,last]
  · simp [row,item,last,safe,show i+1 < n by omega]

theorem written (a b k : Nat) (valid : domain a b) (bound : k < a)
    (e : Entry) (he : e ∈ updates a b k) :
    (graph a b k)[e.1]? = some e.2 := by
  simp [updates,entries] at he
  rcases he with rfl | ⟨i,h,rfl⟩ | ⟨i,h,rfl⟩
  · exact first a b k
  · simp only [rowExact _ _ _ _ _ h,(pos _ _ _).1]
    exact left a b k i valid h
  · simp only [rowExact _ _ _ _ _ h,(pos _ _ _).2]
    exact right a b k i valid bound h

theorem covered (a b k j : Nat) (valid : domain a b) (bound : k < a)
    (hj : j < 1+a+b) : ∃ c, (j,c) ∈ updates a b k := by
  have ha : ∀ i < a, ∃ c, (posA k b i,c) ∈ updates a b k := by
    intro i hi
    refine ⟨row 0 k b a i,List.mem_cons_of_mem _ (List.mem_append_left _ ?_)⟩
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by simp [(pos _ _ _).1]⟩
  have hb : ∀ i < b, ∃ c, (posB k i,c) ∈ updates a b k := by
    intro i hi
    refine ⟨row 1 k b b i,List.mem_cons_of_mem _ (List.mem_append_right _ ?_)⟩
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by simp [(pos _ _ _).2]⟩
  unfold domain at valid
  by_cases z : j=0
  · subst j; exact ⟨_,List.mem_cons_self⟩
  by_cases p : j=1
  · subst j;exact ha 0 (by omega)
  by_cases q : j=2
  · subst j;exact hb 0 (by omega)
  by_cases x : j ≤ 2+k
  · rw [show j=posA k b (j-2) by unfold posA;repeat' first | omega | split]
    exact ha _ (by omega)
  by_cases y : j ≤ 1+k+b
  · rw [show j=posB k (j-2-k) by unfold posB;repeat' first | omega | split]
    exact hb _ (by omega)
  rw [show j=posA k b (j-1-b) by unfold posA;repeat' first | omega | split]
  exact ha _ (by omega)

theorem lastWrite (xs : List Entry) (s : Nat → Record) (j : Nat) (r : Record)
    (ok : ∀ e ∈ xs, e.1=j → e.2=r) (live : s j=r ∨ ∃ c, (j,c) ∈ xs) :
    xs.foldl write s j = r := by
  induction xs generalizing s with
  | nil => simp_all
  | cons e xs ih =>
    rw [List.foldl_cons]
    apply ih _ (fun d hd => ok _ (List.mem_cons_of_mem _ hd))
    by_cases hit : e.1=j
    · exact .inl (by simp [write,hit,ok _ (by simp) hit])
    simp only [write,Ne.symm hit,↓reduceIte]
    rcases live with h|⟨c,h⟩
    · exact .inl h
    rcases List.mem_cons.mp h with h|h
    · subst e;contradiction
    exact .inr ⟨c,h⟩

theorem exactGraph (a b : Nat) (valid : domain a b) : make a b = graph a b (cut a b) := by
  unfold make
  rw [cutExact]
  let k := cut a b
  have bound := cutBound a b valid
  apply List.map_congr_left
  intro j hj
  have small := List.mem_range.mp hj
  apply lastWrite _ _ _ _ _ (.inr (covered a b k j valid bound small))
  intro e he eq
  have h := written a b k valid bound e he
  rw [eq,lookup a b k j small] at h
  exact (Option.some.inj h).symm

theorem accepted (a b : Nat) (valid : domain a b) :
    Cells.Chains.read (make a b) = some (a,b) := by
  rw [exactGraph a b valid]
  exact graphAccepted a b valid

end CellGraphs.Chain

namespace CellGraphs.Share
open Cells Cells.Sharing

def run (raw : List Nat) : Option (List Nat) := do
  guard (raw.take 6 == [181,238,156,114,1,1])
  let ([0],cs) ← Wide.unpack raw | none
  let xs ← Cells.Sharing.read cs
  return Wide.pack 1 1 [0] (make xs)

theorem wire (raw : List Nat) : run raw = canonical raw := by
  unfold run
  rw [show make = graph by funext xs; exact exactGraph xs]
  rfl

theorem search (xs : List Branch) :
    (∀ b ∈ xs, b ∈ (discover xs).1) ∧
      ∀ b ∈ (discover xs).1, ∀ i ∈ children b, i ∈ (discover xs).2 := by
  simp only [tables,List.mem_reverse,branchMem,leafMem]
  exact ⟨fun _ h => h,fun b hb _ hi => ⟨b,hb,hi⟩⟩

end CellGraphs.Share

namespace CellGraphs.Chain
open Cells Cells.Chains
theorem traceBound (cs : List Record) (label fuel i n : Nat)
    (ok : Cells.Chains.trace cs label fuel i = some n) : n ≤ fuel := by
  induction fuel generalizing i n with
  | zero => simp [Cells.Chains.trace] at ok
  | succ fuel ih =>
    rw [Cells.Chains.trace] at ok
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨c,_,_,_,hs⟩ := ok
    split at hs
    · simp at hs;omega
    · simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨_,_,d,h,eq⟩ := hs
      have := ih _ d h
      change some (d+1) = some n at eq
      simp at eq;omega
    · contradiction

theorem bounds (cs : List Record) (a b : Nat) (ok : Cells.Chains.read cs = some (a,b)) :
    domain a b ∧ cs.length = 1+a+b ∧ a+b < 256 := by
  unfold Cells.Chains.read at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,c,_,_,_,m⟩ := ok
  split at m
  · simp only [Option.bind_eq_some_iff] at m
    obtain ⟨u,hu,v,hv,_,test,e⟩ := m
    simp [guard] at test
    have l := traceBound _ _ _ _ _ hu
    have r := traceBound _ _ _ _ _ hv
    simp at e
    unfold domain
    omega
  · contradiction

def run (raw : List Nat) : Option (List Nat) := do
  let ([0],cs) ← Wide.unpack raw | none
  let (a,b) ← Cells.Chains.read cs
  guard (raw.take 6 == [181,238,156,114,1,width a b])
  return Wide.pack 1 (width a b) [0] (make a b)

theorem wire (raw : List Nat) : run raw = canonical raw := by
  apply Option.ext
  intro out
  unfold run canonical
  simp only [bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  split
  · simp only [Option.bind_eq_some_iff]
    apply exists_congr
    rintro ⟨a,b⟩
    apply and_congr_right
    intro h
    rw [exactGraph a b (bounds _ _ _ h).1]
  · split <;> first | rfl | contradiction | grind
end CellGraphs.Chain

namespace CellGraphs.Share
open Cells Cells.Sharing

-- Restrict the existing input proof to the local field bounds.
theorem inputBounds (cs : List Record) (xs : List Branch) (ok : Cells.Sharing.read cs = some xs) :
    bounded xs ∧ 2 ≤ xs.length ∧ (branches xs).length ≤ 2 := by
  unfold Cells.Sharing.read at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,r,hr,_,payload,_,links,_,_,_,hloop,readOk⟩ := ok
  simp [guard] at payload links
  let start := if r.refs.contains 2 then 3 else 2
  change r.refs.mapM (readBranch cs start) = some xs at readOk
  have ord : ordinary cs start := by
    have t := Order.checked hloop (fun (c,i) =>
      c.special = false ∧ c.odd = false ∧ (start ≤ i → c.refs = [])) (by
        intro x s e
        obtain ⟨_,h1,h2⟩ := Option.bind_eq_some_iff.mp e
        simp [guard] at h1
        unfold start
        split at h2 <;> split at h2
        all_goals simp [Option.bind_eq_some_iff,guard] at h2 <;> grind)
    intro i c h
    exact t (c,i) (List.mem_zipIdx_iff_getElem?.mpr h)
  let g := fun i => (readBranch cs start i).getD (0,0,0)
  obtain ⟨eq,mem⟩ := liftMap _ _ _ readOk (0,0,0)
  change xs = r.refs.map g at eq
  have len := congrArg List.length eq
  rw [List.length_map] at len
  have sub : branches xs ⊆ [g 1,g 2] := by
    intro b hb
    have m := (branchMem _ _).mp hb
    rw [eq] at m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    have z := links.2 j hj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> simp
  have uniq : (branches xs).Nodup := unique _
  refine ⟨⟨by omega,?_⟩,by omega,uniq.length_le_of_subset sub⟩
  intro b hb
  rw [eq] at hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  obtain ⟨b,_,v⟩ := mem i hi
  simpa [g,v] using (readBranchOk cs start i b ord v).1

theorem source (cs : List Record) (xs : List Branch) (ok : Cells.Sharing.read cs = some xs) :
    ((xs.map packKey).map decodeKey = xs) ∧
    (∀ b ∈ xs, ∀ c ∈ xs, packKey b = packKey c ↔ b = c) ∧
    (make xs).length ≤ 5 ∧ Wide.fits 1 1 [0] (make xs) := by
  obtain ⟨h,_,cap⟩ := inputBounds cs xs ok
  rw [exactGraph]
  have sizes := layerSizes xs h
  refine ⟨?_,fun b hb c hc => keyEq b c (h.2 b hb) (h.2 c hc),?_,fitsGraph xs h⟩
  · rw [List.map_map]
    have eq : ∀ b ∈ xs, (decodeKey ∘ packKey) b = id b := fun b hb => (unpack b (h.2 b hb)).2
    rw [List.map_congr_left eq,List.map_id]
  · simp [graph]; omega
end CellGraphs.Share

namespace CellGraphs.Chain
open Cells Cells.Chains
theorem output (cs : List Record) (a b : Nat) (ok : Cells.Chains.read cs = some (a,b)) :
    width a b = (if cs.length < 65 then 1 else 2) ∧
    Wide.fits 1 (width a b) [0] (make a b) ∧
    run (Wide.pack 1 (width a b) [0] (make a b)) = some (Wide.pack 1 (width a b) [0] (make a b)) := by
  obtain ⟨h,len,_⟩ := bounds cs a b ok
  rw [len,exactGraph _ _ h,wire]
  exact ⟨rfl,fits a b _ h (cutBound _ _ h),fixed a b h⟩
end CellGraphs.Chain

#print axioms CellOrder.slot
#print axioms CellOrder.full
#print axioms CellOrder.partialList
#print axioms CellOrder.scan
#print axioms CellOrder.finishExact
#print axioms CellOrder.programExact
#print axioms CellOrder.ranges
#print axioms CellOrder.descriptor
#print axioms CellOrder.labels
#print axioms CellOrder.targets
#print axioms CellOrder.wireAll
#print axioms CellOrder.verdict
#print axioms CellOrder.roots
#print axioms CellOrder.oneByte
#print axioms CellOrder.row
#print axioms CellOrder.output
#print axioms CellGraphs.Share.unpack
#print axioms CellGraphs.Share.inject
#print axioms CellGraphs.Share.fuse
#print axioms CellGraphs.Share.mirror
#print axioms CellGraphs.Share.reverseSlots
#print axioms CellGraphs.Share.tables
#print axioms CellGraphs.Share.position
#print axioms CellGraphs.Share.exactGraph
#print axioms CellGraphs.Chain.cutExact
#print axioms CellGraphs.Chain.pos
#print axioms CellGraphs.Chain.rowExact
#print axioms CellGraphs.Chain.written
#print axioms CellGraphs.Chain.covered
#print axioms CellGraphs.Chain.lastWrite
#print axioms CellGraphs.Chain.exactGraph
#print axioms CellGraphs.Chain.accepted
#print axioms CellGraphs.Share.wire
#print axioms CellGraphs.Share.search
#print axioms CellGraphs.Chain.traceBound
#print axioms CellGraphs.Chain.bounds
#print axioms CellGraphs.Chain.wire
#print axioms CellGraphs.Share.inputBounds
#print axioms CellGraphs.Share.source
#print axioms CellGraphs.Chain.output
