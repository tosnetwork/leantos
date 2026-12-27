import DigestInput

namespace CellCharges

-- Track loads across CTOS and SHA256C followed by DROP. A key is an
-- input label for the remaining chain. Loads, including a malformed row,
-- update the cache before execution continues or fails.

open DigestInput

structure Row where
  key : Chain
  data : List UInt8
  part : Bool
  fork : Bool

def chunk (r : Row) (s : Seen) : Chunk := ⟨r.data,r.part,r.fork,s r.key⟩

def observeRows (s : Seen) : List Row → List Chunk
  | [] => []
  | r::rs => chunk r s :: observeRows (insertKey s r.key) rs

def visit : Nat → List Row → List Event × Bool
  | _, [] => ([],true)
  | 0, _::_ => ([],false)
  | n+1, r::rs =>
    if r.part || r.fork then ([.load r.key],false)
    else
      let w := visit n rs
      (.load r.key :: .fixed (1+r.data.length/33)::w.1,w.2)

theorem link (rs : List Row) (s : Seen) (n : Nat) :
    let w := walk n (observeRows s rs)
    w.1.isSome = (visit n rs).2 ∧ w.2 = (schedule (visit n rs).1 s).1 := by
  induction rs generalizing s n with
  | nil => simp [observeRows,walk,visit,schedule]
  | cons r rs ih =>
    cases n with
    | zero => simp [observeRows,walk,visit,schedule]
    | succ n =>
      specialize ih (insertKey s r.key) n
      by_cases p : r.part = true
      · simp [observeRows,walk,visit,good,loadFee,chunk,p,schedule,issue]
      by_cases q : r.fork = true
      · simp [observeRows,walk,visit,good,loadFee,chunk,q,schedule,issue]
      simp [observeRows,walk,visit,good,loadFee,byteFee,chunk,p,q,schedule,issue]
      exact ih

theorem acceptedRows (rs : List Row) (s : Seen) (n : Nat) :
    (visit n rs).2 = true ↔ (observeRows s rs).length ≤ n ∧ ∀ c ∈ observeRows s rs, good c := by
  rw [← (link rs s n).1,accepted]

theorem failShape (r : Row) (rs : List Row) (n : Nat) (h : r.part = true ∨ r.fork = true) :
    visit (n+1) (r::rs) = ([.load r.key],false) := by
  rcases h with h|h <;> simp [visit,h]

theorem failDepth (r : Row) (rs : List Row) : visit 0 (r::rs) = ([],false) := rfl

def labels : List Event → List Chain
  | [] => []
  | .fixed _::es => labels es
  | .load k::es => k::labels es

theorem union (es : List Event) (s : Seen) (k : Chain) :
    (schedule es s).2 k = true ↔ s k = true ∨ k ∈ labels es := by
  induction es generalizing s with
  | nil => simp [schedule,labels]
  | cons e es ih =>
    cases e with
    | fixed _ => exact ih s
    | load j =>
      simp only [schedule,issue,labels,List.mem_cons]
      rw [ih]
      by_cases h : k = j <;> simp [insertKey,h]

theorem transfer (es fs : List Event) (s : Seen) :
    (schedule (es++fs) s).2 = (schedule fs (schedule es s).2).2 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (issue s e).2

def floorBill : List Event → Nat
  | [] => 0
  | .fixed x::es => x+floorBill es
  | .load _::es => 25+floorBill es

def cold : List Event → Seen → Nat
  | [], _ => 0
  | .fixed _::es,s => cold es s
  | .load k::es,s => (if s k then 0 else 1) + cold es (insertKey s k)

theorem charge (es : List Event) (s : Seen) :
    (schedule es s).1.sum = floorBill es + 75*cold es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | fixed x => simp [schedule,issue,ih,floorBill,cold,Nat.add_assoc]
    | load k =>
      simp only [schedule,issue,List.sum_cons,floorBill,cold,ih]
      split <;> omega

theorem hot (es : List Event) (s : Seen) (h : ∀ k ∈ labels es, s k = true) :
    cold es s = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | fixed n => exact ih _ h
    | load k =>
      simp only [labels,List.forall_mem_cons] at h
      have tail := ih (insertKey s k) (by intro j p; simp [insertKey,h.2 j p])
      simp [cold,h.1,tail]

theorem reused (es fs : List Event) (s : Seen) (h : ∀ k ∈ labels fs, k ∈ labels es) :
    (schedule (es++fs) s).1.sum = (schedule es s).1.sum + floorBill fs := by
  have all : ∀ k ∈ labels fs, (schedule es s).2 k = true :=
    fun k p => (union _ _ _).mpr (Or.inr (h _ p))
  rw [sequenceFees,List.sum_append,charge fs,hot _ _ all]
  simp

theorem previous (es : List Event) (s : Seen) (k : Chain) :
    (issue (schedule es s).2 (.load k)).1 = 25 ↔ s k = true ∨ k ∈ labels es := by
  rw [← union]
  simp [issue]

abbrev Frame := List Event

def frames : List Frame → List Event := List.flatten

def run (g u n : Nat) (s : Seen) : List Frame → Nat × Nat × Seen
  | [] => (u,n,s)
  | f::fs =>
    let r := execute g f s u
    if g < r.1 then (r.1,n+2,r.2) else run g r.1 (n+1) r.2 fs

theorem splitRun (g u : Nat) (s : Seen) (es fs : List Event) (h : u ≤ g) :
    execute g (es++fs) s u =
      let r := execute g es s u
      if g < r.1 then r else execute g fs r.2 r.1 := by
  induction es generalizing s u with
  | nil => simp [execute,Nat.not_lt.mpr h]
  | cons e es ih =>
    simp only [List.cons_append,execute]
    split
    · simp_all
    · exact ih _ _ (by omega)

theorem sameMeter (g u n : Nat) (s : Seen) (fs : List Frame) (h : u ≤ g) :
    let r := run g u n s fs
    (r.1,r.2.2) = execute g (frames fs) s u := by
  induction fs generalizing s u n with
  | nil => rfl
  | cons f fs ih =>
    simp only [frames,List.flatten_cons,run,splitRun g u s f _ h]
    split
    · rfl
    · exact ih _ _ _ (by omega)

theorem allPaid (g u n : Nat) (s : Seen) (fs : List Frame)
    (paid : u+(schedule (frames fs) s).1.sum ≤ g) :
    run g u n s fs = (u+(schedule (frames fs) s).1.sum,n+fs.length,(schedule (frames fs) s).2) := by
  induction fs generalizing u n s with
  | nil => simp [run,frames,schedule]
  | cons f fs ih =>
    simp only [frames,List.flatten_cons,sequenceFees,List.sum_append,transfer,List.length_cons] at paid ⊢
    simp only [run,funded f s g u (by omega)]
    rw [ite_eq_right (by omega),ih _ _ _ (by unfold frames;omega)]
    unfold frames
    simp [Nat.add_assoc,Nat.add_comm 1 fs.length]

inductive Action where
  | openCell (k : Chain)
  | hash (rs : List Row)

def tape : List Action → List Frame × Nat
  | [] => ([ [ .fixed 5 ] ],0)
  | .openCell k::l =>
    let y := tape l
    ([.fixed 18,.load k]::[.fixed 18]::y.1,y.2)
  | .hash rs::l =>
    let v := visit 512 rs
    if v.2 then
      let y := tape l
      ((.fixed 26::v.1)::[.fixed 18]::y.1,y.2)
    else ([(.fixed 26::v.1),[.fixed 50]],9)

def valid : Action → Prop
  | .openCell _ => True
  | .hash rs => (visit 512 rs).2 = true

def pair : Action → List Frame
  | .openCell k => [[.fixed 18,.load k],[.fixed 18]]
  | .hash rs => [.fixed 26::(visit 512 rs).1,[.fixed 18]]

theorem join (pre rest : List Action) (ok : ∀ a ∈ pre, valid a) :
    tape (pre++rest) = (pre.flatMap pair ++ (tape rest).1,(tape rest).2) := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have h := ok a (by simp)
    specialize ih (fun x p => ok x (by simp [p]))
    cases a <;> simp [valid] at h <;> simp [tape,pair,h,ih]

theorem rejected (pre rest : List Action) (rs : List Row)
    (ok : ∀ a ∈ pre, valid a) (bad : (visit 512 rs).2 = false) :
    tape (pre++Action.hash rs::rest) =
      (pre.flatMap pair ++ [(.fixed 26::(visit 512 rs).1),[.fixed 50]],9) := by
  rw [join _ _ ok]
  simp [tape,bad]

theorem branch (l : List Action) : (tape l).2 = 0 ↔ ∀ a ∈ l, valid a := by
  induction l with
  | nil => simp [tape]
  | cons a l ih =>
    cases a with
    | openCell _ => simp [tape,valid,ih]
    | hash rs =>
      cases h : (visit 512 rs).2 <;> simp [tape,valid,h,ih]

def result (g : Nat) (s : Seen) (l : List Action) : Int × Nat × Nat :=
  let t := tape l
  let y := run g 0 0 s t.1
  (if g < y.1 then -14 else t.2,y.1,y.2.1)

theorem paidResult (g : Nat) (s : Seen) (l : List Action)
    (h : (schedule (frames (tape l).1) s).1.sum ≤ g) :
    result g s l = (↑(tape l).2,(schedule (frames (tape l).1) s).1.sum,(tape l).1.length) := by
  simp [result,allPaid g 0 0 s (tape l).1 (by simpa using h),Nat.not_lt.mpr h]

theorem count (l : List Action) (ok : ∀ a ∈ l, valid a) :
    (tape l).1.length = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h := ok a (by simp)
    specialize ih (fun x p => ok x (by simp [p]))
    cases a <;> simp [valid] at h <;> simp [tape,h,ih] <;> omega

def rowsOf : Chain → List Row
  | [] => []
  | b::bs => ⟨b::bs,b,false,false⟩::rowsOf bs

theorem ordinary (xs : Chain) (n : Nat) (h : xs.length ≤ n) :
    visit n (rowsOf xs) = (loads xs,true) := by
  induction xs generalizing n with
  | nil => simp [rowsOf,visit,loads]
  | cons b bs ih =>
    cases n with
    | zero => simp at h
    | succ n => simp [rowsOf,visit,loads,ih n (by simpa using h)]

def firstKeys : List Event → Seen → List Chain
  | [],_ => []
  | .fixed _::es,s => firstKeys es s
  | .load k::es,s =>
    let r := firstKeys es (insertKey s k)
    if s k then r else k::r

theorem initiallyCold (es : List Event) (s : Seen) (k : Chain) :
    k ∈ firstKeys es s ↔ s k = false ∧ k ∈ labels es := by
  induction es generalizing s with
  | nil => simp [firstKeys,labels]
  | cons e es ih =>
    cases e with
    | fixed _ => exact ih s
    | load j =>
      by_cases h : k = j
      · subst j
        cases v : s k <;> simp [firstKeys,v,labels,ih,insertKey]
      · cases v : s j <;> simp [firstKeys,v,labels,ih,insertKey,h]

theorem uniqueKeys (es : List Event) (s : Seen) : (firstKeys es s).Nodup := by
  induction es generalizing s with
  | nil => simp [firstKeys]
  | cons e es ih =>
    cases e with
    | fixed _ => exact ih s
    | load k =>
      cases v : s k <;> simp [firstKeys,v,ih,initiallyCold,insertKey]

theorem keyCount (es : List Event) (s : Seen) : cold es s = (firstKeys es s).length := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | fixed _ => exact ih s
    | load k =>
      cases v : s k <;> simp [firstKeys,cold,v,ih,Nat.add_comm]

theorem orderCost (es fs : List Event) (s : Seen)
    (same : ∀ k, k ∈ labels es ↔ k ∈ labels fs)
    (fixedFees : floorBill es = floorBill fs) :
    (schedule es s).1.sum = (schedule fs s).1.sum := by
  rw [charge,charge,fixedFees,keyCount,keyCount]
  have p : (firstKeys es s).Perm (firstKeys fs s) := by
    apply List.perm_ext_iff_of_nodup (uniqueKeys es s) (uniqueKeys fs s) |>.mpr
    intro k
    simp [initiallyCold,same]
  rw [p.length_eq]

theorem stopAt (pre post : List Frame) (g : Nat) (s : Seen) (e : Event)
    (h : (schedule (frames pre) s).1.sum ≤ g)
    (low : g < (schedule (frames pre) s).1.sum + (issue (schedule (frames pre) s).2 e).1) :
    let r := run g 0 0 s (pre++[e]::post)
    (r.1,r.2.2) = ((schedule (frames pre) s).1.sum + (issue (schedule (frames pre) s).2 e).1,
      (issue (schedule (frames pre) s).2 e).2) := by
  dsimp only
  rw [sameMeter _ _ _ _ _ (by omega)]
  simp only [frames,List.flatten_append,List.flatten_cons,List.cons_append,List.nil_append]
  simpa [frames] using cut (frames pre) (frames post) s g 0 e (by simpa) (by simpa)

#guard (schedule [.load [],.load []] (fun _ => false)).1 == [100,25]
#guard (visit 1 [⟨[],[],true,false⟩]).2 == false

end CellCharges

#print axioms CellCharges.link
#print axioms CellCharges.acceptedRows
#print axioms CellCharges.failShape
#print axioms CellCharges.failDepth
#print axioms CellCharges.union
#print axioms CellCharges.transfer
#print axioms CellCharges.charge
#print axioms CellCharges.hot
#print axioms CellCharges.reused
#print axioms CellCharges.previous
#print axioms CellCharges.splitRun
#print axioms CellCharges.sameMeter
#print axioms CellCharges.allPaid
#print axioms CellCharges.join
#print axioms CellCharges.rejected
#print axioms CellCharges.branch
#print axioms CellCharges.paidResult
#print axioms CellCharges.count
#print axioms CellCharges.ordinary
#print axioms CellCharges.initiallyCold
#print axioms CellCharges.uniqueKeys
#print axioms CellCharges.keyCount
#print axioms CellCharges.orderCost
#print axioms CellCharges.stopAt
