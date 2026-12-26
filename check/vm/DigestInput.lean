import Machine

namespace DigestInput
open Machine.Digests

-- A decoded ordinary cell. The list gives the path of first references.
-- A fork records that a second reference is present. Partial bytes stop SHA256C.
structure Chunk where
  data : List UInt8
  partialByte : Bool
  fork : Bool
  warm : Bool

def loadFee (c : Chunk) := if c.warm then 25 else 100
def byteFee (c : Chunk) := 1 + c.data.length / 33
def good (c : Chunk) := c.partialByte = false ∧ c.fork = false
instance (c : Chunk) : Decidable (good c) := by unfold good; infer_instance

def stream (xs : List Chunk) := xs.flatMap Chunk.data
def fees (xs : List Chunk) := xs.flatMap fun c => [loadFee c,byteFee c]

-- The depth check precedes the load. Shape checks precede the byte charge.
def walk : Nat → List Chunk → Option (List UInt8) × List Nat
  | _, [] => (some [],[])
  | 0, _::_ => (none,[])
  | n+1, c::cs =>
    if good c then
      let r := walk n cs
      (r.1.map (c.data ++ ·), loadFee c :: byteFee c :: r.2)
    else (none,[loadFee c])

theorem accepted (n : Nat) (xs : List Chunk) :
    (walk n xs).1.isSome = true ↔ xs.length ≤ n ∧ ∀ c ∈ xs, good c := by
  induction xs generalizing n with
  | nil => simp [walk]
  | cons a xs ih =>
    cases n with
    | zero => simp [walk]
    | succ n =>
      by_cases h : good a <;> simp [walk,h,ih]

theorem complete (n : Nat) (xs : List Chunk)
    (len : xs.length ≤ n) (ok : ∀ c ∈ xs, good c) :
    walk n xs = (some (stream xs),fees xs) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at len
      simp [walk,ok a (by simp),ih n len (by simp_all),stream,fees]

theorem prefixError (xs ys : List Chunk) (n : Nat) (ok : ∀ c ∈ xs, good c)
    (len : xs.length ≤ n) (failed : (walk (n-xs.length) ys).1 = none) :
    walk n (xs ++ ys) = (none,fees xs ++ (walk (n-xs.length) ys).2) := by
  induction xs generalizing n with
  | nil => simp [fees,Prod.ext_iff,failed] at *
  | cons a xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub] at len failed ⊢
      simp [walk,ok a (by simp),ih n (by simp_all) len failed,fees]

theorem invalid (xs ys : List Chunk) (a : Chunk) (ok : ∀ c ∈ xs, good c)
    (len : xs.length < 512) (bad : ¬ good a) :
    walk 512 (xs ++ a::ys) = (none,fees xs ++ [loadFee a]) := by
  have h : walk (512-xs.length) (a::ys) = (none,[loadFee a]) := by
    cases eq : 512-xs.length with
    | zero => omega
    | succ => simp [walk,bad]
  rw [prefixError xs _ 512 ok (by omega) (by simp [h]),h]

theorem tooLong (xs ys : List Chunk) (a : Chunk) (ok : ∀ c ∈ xs, good c)
    (len : xs.length = 512) :
    walk 512 (xs ++ a::ys) = (none,fees xs) := by
  rw [prefixError xs _ 512 ok (by omega) (by simp [len,walk])]
  simp [len,walk]

theorem bytes (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (stream xs).length ≤ 127 * xs.length := by
  induction xs with
  | nil => simp [stream]
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at size
    specialize ih size.2
    simp only [stream,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem byteLimit (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127)
    (len : xs.length ≤ 512) : (stream xs).length * 8 < 2 * 2^20 * 8 := by
  have := bytes xs size
  omega

theorem bound (n : Nat) (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (walk n xs).2.sum ≤ 104*n := by
  induction xs generalizing n with
  | nil => simp [walk]
  | cons a xs ih =>
    cases n with
    | zero => simp [walk]
    | succ n =>
      simp only [List.forall_mem_cons] at size
      specialize ih n size.2
      simp only [walk]
      split <;> simp [byteFee,loadFee] <;> split <;> omega

-- k = 4..8 selects HASHCU, HASHSU, SHA256U, SHA256C or HASHBU.
-- A builder fixture uses NEWC and STS first. For operand errors the fixture
-- invokes the instruction directly. The result words are supplied externally.
def charges (k t : Nat) (part : Bool) (xs : List Chunk) : Nat × List Nat :=
  if t ≠ 0 then (if t = 1 then 2 else 7,[26,50])
  else if k = 8 then (0,[18,18,26,5])
  else if k = 5 then (0,[26,500,5])
  else if k = 6 ∧ part then (9,[26,50])
  else if k = 7 then
    let r := walk 512 xs
    if r.1.isSome then (0,26::r.2 ++ [5]) else (9,26::r.2 ++ [50])
  else (0,[26,5])

def planFor (k t : Nat) (part : Bool) (xs : List Chunk) (words : List Nat) : Meter :=
  let p := charges k t part xs
  ⟨p.2,p.1,words⟩

theorem operand (k t : Nat) (b : Bool) (xs : List Chunk) (h : t = 1 ∨ t = 2) :
    charges k t b xs = (if t = 1 then 2 else 7,[26,50]) := by
  rcases h with rfl|rfl <;> rfl

theorem materialize (xs : List Chunk) (b : Bool) :
    charges 4 0 b xs = (0,[26,5]) ∧ charges 5 0 b xs = (0,[26,500,5]) ∧
    charges 8 0 b xs = (0,[18,18,26,5]) := by exact ⟨rfl,rfl,rfl⟩

theorem alignment (bits : Nat) (xs : List Chunk) :
    charges 6 0 (decide (bits % 8 ≠ 0)) xs =
      if bits % 8 = 0 then (0,[26,5]) else (9,[26,50]) := by
  by_cases h : bits % 8 = 0 <;> simp [charges,h]

theorem snakeReturn (xs : List Chunk) (w : List Nat) (g : Nat) :
    (settle (planFor 7 0 false xs w) g).1 = 0 ↔
      xs.length ≤ 512 ∧ (∀ c ∈ xs, good c) ∧ 31 + (fees xs).sum ≤ g := by
  rw [firstReturn]
  by_cases h : (walk 512 xs).1.isSome = true
  · obtain ⟨len,ok⟩ := (accepted _ _).mp h
    simp [planFor,bill,charges,complete _ _ len ok,len]
    exact ⟨fun h => ⟨ok,by omega⟩,fun h => by omega⟩
  · have bad := mt (accepted 512 xs).mpr h
    simp [planFor,charges,h]
    exact fun a b => False.elim (bad ⟨a,b⟩)

theorem gasWord (k t : Nat) (part : Bool) (xs : List Chunk) (w : List Nat) (g : Nat)
    (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (settle (planFor k t part xs w) g).2.1 < 2^16 := by
  have upper := bound 512 xs size
  apply Nat.lt_of_le_of_lt (noWrap _ g 53324 _) (by decide)
  simp only [bill,planFor,charges]
  (repeat' split) <;> simp <;> omega

theorem sameStream (h : List UInt8 → Nat) (xs ys : List Chunk)
    (hx : xs.length ≤ 512) (hy : ys.length ≤ 512)
    (ax : ∀ c ∈ xs, good c) (ay : ∀ c ∈ ys, good c)
    (same : stream xs = stream ys) :
    (walk 512 xs).1.map h = (walk 512 ys).1.map h := by
  rw [complete _ _ hx ax,complete _ _ hy ay,same]

theorem stop (k t g lo hi : Nat) (b : Bool) (xs : List Chunk) (w : List Nat)
    (cut : interval (planFor k t b xs w) g lo hi) :
    settle (planFor k t b xs w) g = (14,hi,[hi]) :=
  stepCost _ _ _ _ cut

def fresh (n : Nat) (partialByte := false) : Chunk :=
  ⟨List.replicate n 0,partialByte,false,false⟩
def sample (x : Nat) :=
  if x = 4 then [fresh 1,fresh 2] else [fresh ([0,3,127][x]?.getD 0) (x == 3)]

set_option maxRecDepth 4096 in
theorem oldFees (k x t : Nat) (hk : 4 ≤ k ∧ k ≤ 8) (ht : t ≤ 2)
    (hx : x < (if k = 7 then 5 else 4)) :
    charges k t (x == 3) (sample x) = (error k x t,(meter k 0 x t).fees) := by
  have ops : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  have classes : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  have casesX : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by split at hx <;> omega
  rcases ops with rfl|rfl|rfl|rfl|rfl <;> rcases classes with rfl|rfl|rfl <;>
    rcases casesX with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem original (k x t g : Nat) (hk : 4 ≤ k ∧ k ≤ 8) (ht : t ≤ 2)
    (hx : x < (if k = 7 then 5 else 4)) :
    settle (planFor k t (x == 3) (sample x) (layout k 0)) g = run k 0 x t g := by
  unfold planFor
  rw [oldFees _ _ _ hk ht hx]
  rfl


-- Feed the primitive only the ordered bytes read from the chain.
def snakeResult (h : List UInt8 → Nat) (xs : List Chunk) (g : Nat) :=
  settle (planFor 7 0 false xs ((walk 512 xs).1.map h).toList) g

theorem returned (h : List UInt8 → Nat) (xs : List Chunk) (g : Nat)
    (success : (snakeResult h xs g).1 = 0) :
    snakeResult h xs g = (0,31 + (fees xs).sum,[h (stream xs)]) := by
  unfold snakeResult at *
  obtain ⟨len,ok,paid⟩ := (snakeReturn _ _ _).mp success
  rw [completedBill _ _ ((firstReturn _ _).mp success).2]
  simp [bill,planFor,charges,complete _ _ len ok]
  omega

theorem twoChunks :
    (fees [fresh 32,fresh 1]).sum = 202 ∧ (fees [fresh 33]).sum = 102 ∧
    stream [fresh 32,fresh 1] = stream [fresh 33] := by decide

-- On a second visit the same ordinary cells are all present in the VM cache.
def revisit (xs : List Chunk) := xs.map fun c => {c with warm := true}

theorem reloaded (xs : List Chunk) (len : xs.length ≤ 512) (ok : ∀ c ∈ xs, good c) :
    walk 512 (revisit xs) = (some (stream xs),fees (revisit xs)) := by
  rw [complete]
  · simp [stream,revisit,List.flatMap_map]
  · simpa [revisit] using len
  · intro c mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact ok x h

theorem savings (xs : List Chunk) (cold : ∀ c ∈ xs, c.warm = false) :
    (fees xs).sum = (fees (revisit xs)).sum + 75*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at cold
    specialize ih cold.2
    simp [fees,revisit,loadFee,byteFee,cold.1] at ih ⊢
    omega

-- DUP, SHA256C, SWAP, SHA256C, implicit return. Both walks are well formed.
def twice (xs : List Chunk) (words : List Nat) : Meter :=
  ⟨[18,26] ++ fees xs ++ [18,26] ++ fees (revisit xs) ++ [5],0,words⟩

theorem repeated (xs : List Chunk) (words : List Nat) (g : Nat)
    (cold : ∀ c ∈ xs, c.warm = false) :
    (settle (twice xs words) g).1 = 0 ↔
      93 + 2*(fees (revisit xs)).sum + 75*xs.length ≤ g := by
  rw [firstReturn]
  simp [twice,bill,savings xs cold]
  omega

-- Each initially warm cell saves one cold-load premium on the first walk.
def warmCount (xs : List Chunk) := (xs.filter Chunk.warm).length

theorem paired (xs : List Chunk) :
    (fees xs).sum + 75 * warmCount xs =
      (fees (revisit xs)).sum + 75 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : a.warm <;>
      simp [warmCount,fees,revisit,loadFee,byteFee,h] at ih ⊢ <;> omega

theorem mixedReturn (xs : List Chunk) (w : List Nat) (g : Nat) :
    (settle (twice xs w) g).1 = 0 ↔
      93 + 2 * (fees (revisit xs)).sum + 75 * xs.length ≤ g + 75 * warmCount xs := by
  rw [firstReturn]
  have balance := paired xs
  simp [twice,bill]
  omega

theorem cachedBound (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (fees (revisit xs)).sum ≤ 29 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at size
    specialize ih size.2
    simp [fees,revisit,loadFee,byteFee] at ih ⊢
    omega

theorem pairedBound (xs : List Chunk) (w : List Nat) (g : Nat)
    (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (settle (twice xs w) g).2.1 + 75 * warmCount xs ≤ 93 + 133 * xs.length := by
  have h := noWrap (twice xs w) g _ (Nat.le_refl _)
  have balance := paired xs
  have cap := cachedBound xs size
  simp [bill,twice] at h ⊢
  omega

theorem twiceGas (xs : List Chunk) (w : List Nat) (g : Nat)
    (size : ∀ c ∈ xs, c.data.length ≤ 127) (len : xs.length ≤ 512) :
    (settle (twice xs w) g).2.1 ≤ 68189 := by
  have := pairedBound xs w g size
  omega

theorem fullBill (n : Nat) (w : List Nat) :
    bill (twice (List.replicate n (fresh 127)) w) = 93 + 133 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,bill,twice,revisit,fees,loadFee,byteFee,fresh] at ih ⊢
    omega

theorem finalStep (xs : List Chunk) (w : List Nat) (h : bill (twice xs w) = 68189) :
    settle (twice xs w) 68189 = (0,68189,w) ∧
    settle (twice xs w) 68188 = (14,68189,[68189]) := by
  constructor
  · rw [completedBill _ _ (by omega),h]
    rfl
  · apply stepCost _ _ 68184
    refine ⟨[18,26] ++ fees xs ++ [18,26] ++ fees (revisit xs),5,[],rfl,?_,rfl,by decide,by decide⟩
    simp [bill,twice] at h ⊢
    omega

theorem tight (w : List Nat) :
    let xs := List.replicate 512 (fresh 127)
    xs.length = 512 ∧ (∀ c ∈ xs, good c ∧ c.data.length ≤ 127) ∧
    settle (twice xs w) 68189 = (0,68189,w) ∧
    settle (twice xs w) 68188 = (14,68189,[68189]) := by
  intro xs
  have h : bill (twice xs w) = 68189 := fullBill 512 w
  refine ⟨List.length_replicate,?_,?_,?_⟩
  · intro c hc
    rw [(List.mem_replicate.mp hc).2]
    simp [good,fresh]
  · exact (finalStep xs w h).1
  · exact (finalStep xs w h).2

-- For ordinary linear cells the key is the complete remaining chain.
-- The cache represents membership at the moment of a load.
abbrev Chain := List (List UInt8)
abbrev Seen := Chain → Bool

def insertKey (s : Seen) (k : Chain) : Seen :=
  fun x => if x = k then true else s x

inductive Event where
  | fixed (n : Nat)
  | load (k : Chain)

def issue (s : Seen) : Event → Nat × Seen
  | .fixed n => (n,s)
  | .load k => (if s k then 25 else 100,insertKey s k)

def schedule : List Event → Seen → List Nat × Seen
  | [], s => ([],s)
  | e::es, s =>
    let p := issue s e
    let r := schedule es p.2
    (p.1::r.1,r.2)

-- Registration precedes the gas check. No event follows an unpaid charge.
def execute (g : Nat) : List Event → Seen → Nat → Nat × Seen
  | [], s, u => (u,s)
  | e::es, s, u =>
    let p := issue s e
    if g < u+p.1 then (u+p.1,p.2) else execute g es p.2 (u+p.1)

theorem consumed (es : List Event) (s : Seen) (g u : Nat) :
    (execute g es s u).1 = Machine.Page.charge g u (schedule es s).1 := by
  induction es generalizing s u with
  | nil => rfl
  | cons e es ih =>
    simp only [execute,schedule,Machine.Page.charge]
    split <;> simp [ih]

theorem funded (es : List Event) (s : Seen) (g u : Nat)
    (paid : u + (schedule es s).1.sum ≤ g) :
    execute g es s u = (u + (schedule es s).1.sum,(schedule es s).2) := by
  induction es generalizing s u with
  | nil => simp [execute,schedule]
  | cons e es ih =>
    simp only [schedule,List.sum_cons] at paid ⊢
    rw [execute,ite_eq_right (by omega),ih _ _ (by omega),Nat.add_assoc]

theorem cut (before after : List Event) (s : Seen) (g u : Nat) (e : Event)
    (paid : u + (schedule before s).1.sum ≤ g)
    (short : g < u + (schedule before s).1.sum + (issue (schedule before s).2 e).1) :
    execute g (before ++ e::after) s u =
      (u + (schedule before s).1.sum + (issue (schedule before s).2 e).1,
       (issue (schedule before s).2 e).2) := by
  induction before generalizing s u with
  | nil => simp [schedule] at short; simp [execute,schedule,short]
  | cons a xs ih =>
    simp only [schedule,List.sum_cons,List.cons_append,← Nat.add_assoc] at paid short ⊢
    rw [execute,ite_eq_right (by omega),ih _ _ (by omega) short]

def loads : Chain → List Event
  | [] => []
  | b::bs => .load (b::bs) :: .fixed (1+b.length/33) :: loads bs

def observe : Chain → Seen → List Chunk
  | [], _ => []
  | b::bs, s => ⟨b,false,false,s (b::bs)⟩ :: observe bs (insertKey s (b::bs))

theorem planned (xs : Chain) (s : Seen) :
    (schedule (loads xs) s).1 = fees (observe xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp [loads,schedule,issue,observe,fees,loadFee,byteFee] at ih ⊢
    exact ih _

theorem payload (xs : Chain) (s : Seen) :
    (observe xs s).map Chunk.data = xs ∧ ∀ c ∈ observe xs s, good c := by
  induction xs generalizing s with
  | nil => simp [observe]
  | cons b bs ih =>
    specialize ih (insertKey s (b::bs))
    simp [observe,good] at ih ⊢
    exact ih

def keys : Chain → List Chain
  | [] => []
  | b::bs => (b::bs)::keys bs

theorem registered (xs k : Chain) (s : Seen) :
    (schedule (loads xs) s).2 k = true ↔ s k = true ∨ k ∈ keys xs := by
  induction xs generalizing s with
  | nil => simp [loads,schedule,keys]
  | cons b bs ih =>
    simp only [loads,schedule,issue,keys,List.mem_cons]
    rw [ih]
    by_cases h : k = b::bs <;> simp [insertKey,h]

theorem again (xs : Chain) (s t : Seen) (all : ∀ k ∈ keys xs, t k = true) :
    observe xs t = revisit (observe xs s) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons b bs ih =>
    simp only [keys,List.forall_mem_cons] at all
    have rest : ∀ k ∈ keys bs, insertKey t (b::bs) k = true := by
      intro k h
      simp [insertKey,all.2 k h]
    simp [observe,all.1,revisit]
    exact ih _ _ rest

def repeatEvents (xs : Chain) :=
  [.fixed 18,.fixed 26] ++ loads xs ++ [.fixed 18,.fixed 26] ++ loads xs ++ [.fixed 5]

theorem sequenceFees (a b : List Event) (s : Seen) :
    (schedule (a ++ b) s).1 =
      (schedule a s).1 ++ (schedule b (schedule a s).2).1 := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [schedule,ih]

theorem replay (xs : Chain) (s : Seen) (w : List Nat) :
    (schedule (repeatEvents xs) s).1 = (twice (observe xs s) w).fees := by
  have hot := again xs s (schedule (loads xs) s).2
    (fun k mem => (registered xs k s).mpr (.inr mem))
  simp only [repeatEvents,List.append_assoc,List.cons_append,List.nil_append,schedule,issue]
  rw [sequenceFees]
  simp only [schedule,issue,sequenceFees,planned,hot,twice,List.append_assoc,
    List.cons_append,List.nil_append]

theorem repeatedCharge (xs : Chain) (s : Seen) (w : List Nat) (g : Nat) :
    (execute g (repeatEvents xs) s 0).1 = (settle (twice (observe xs s) w) g).2.1 := by
  rw [consumed,replay xs s w]
  simp only [settle,twice,ne_eq,not_true_eq_false,ite_false]
  split <;> rfl

theorem keyLength (xs k : Chain) (mem : k ∈ keys xs) : k.length ≤ xs.length := by
  induction xs with
  | nil => simp [keys] at mem
  | cons a xs ih =>
    simp only [keys,List.mem_cons] at mem
    rcases mem with rfl|mem
    · exact Nat.le_refl _
    · exact Nat.le.step (ih mem)

theorem warmSuffix (prefixCells shared : Chain) (s : Seen)
    (warm : ∀ k ∈ keys shared, s k = true)
    (cold : ∀ k ∈ keys (prefixCells ++ shared), shared.length < k.length → s k = false) :
    warmCount (observe (prefixCells ++ shared) s) = shared.length := by
  induction prefixCells generalizing s with
  | nil =>
    simp only [List.nil_append]
    rw [again shared s s warm]
    have h := congrArg List.length (payload shared s).1
    simp [warmCount,revisit,List.filter_map,Function.comp_def] at *
    rw [List.filter_eq_self.mpr (by intros; rfl)]
    exact h
  | cons a xs ih =>
    let k := a :: (xs ++ shared)
    have head := cold k (by simp [keys,k]) (by simp [k];omega)
    have h := ih (insertKey s k) (by intro j m; simp [insertKey,warm j m]) (by
      intro j m l
      have bound := keyLength _ _ m
      have ne : j ≠ k := by intro eq; rw [eq] at bound; simp [k] at bound; omega
      simp [insertKey,ne,cold j (by simp [keys,m]) l])
    simp only [List.cons_append,observe]
    change warmCount (⟨a,false,false,s k⟩ :: observe _ (insertKey s k)) = _
    simpa [warmCount,head] using h

theorem primed (prefixCells shared : Chain) :
    warmCount (observe (prefixCells ++ shared) (schedule (loads shared) (fun _ => false)).2)
      = shared.length := by
  apply warmSuffix
  · intro k m
    exact (registered _ _ _).mpr (.inr m)
  · intro k m l
    have ne : k ∉ keys shared := fun mem => Nat.not_le.mpr l (keyLength _ _ mem)
    simpa only [Bool.not_eq_true] using
      (show ¬ (schedule (loads shared) (fun _ => false)).2 k = true by simp [registered,ne])

theorem primedBound (xs ys : Chain) (g : Nat)
    (size : ∀ b ∈ xs ++ ys, b.length ≤ 127) :
    let s := (schedule (loads ys) (fun _ => false)).2
    (execute g (repeatEvents (xs ++ ys)) s 0).1 ≤
      93 + 133 * xs.length + 58 * ys.length := by
  intro s
  have eq := (payload (xs ++ ys) s).1
  have len := congrArg List.length eq
  have cap := pairedBound (observe (xs ++ ys) s) [] g (by
    intro c hc
    exact size c.data (eq ▸ List.mem_map.mpr ⟨c,hc,rfl⟩))
  rw [primed] at cap
  rw [repeatedCharge _ _ []]
  simp only [List.length_map,List.length_append] at len
  omega

theorem unpaidLoad (before after : List Event) (s : Seen) (k : Chain) (g : Nat)
    (paid : (schedule before s).1.sum ≤ g)
    (short : g < (schedule before s).1.sum + (issue (schedule before s).2 (.load k)).1) :
    (execute g (before ++ .load k :: after) s 0).2 = insertKey (schedule before s).2 k := by
  rw [cut _ _ _ _ _ _ (by simpa) (by simpa)]
  rfl

-- SHA256C and DROP on one chain, followed by two walks of another.
def preludeEvents (prior xs : Chain) :=
  [.fixed 26] ++ loads prior ++ [.fixed 18] ++ repeatEvents xs

theorem preludeFees (prior xs : Chain) (s : Seen) :
    (schedule (preludeEvents prior xs) s).1 =
      26 :: fees (observe prior s) ++ [18] ++
        (twice (observe xs (schedule (loads prior) s).2) []).fees := by
  simp only [preludeEvents,List.append_assoc,List.cons_append,List.nil_append,schedule,issue]
  rw [sequenceFees]
  simp only [schedule,issue,planned,replay xs _ []]

end DigestInput
#print axioms DigestInput.accepted
#print axioms DigestInput.complete
#print axioms DigestInput.prefixError
#print axioms DigestInput.invalid
#print axioms DigestInput.tooLong
#print axioms DigestInput.bytes
#print axioms DigestInput.byteLimit
#print axioms DigestInput.bound
#print axioms DigestInput.operand
#print axioms DigestInput.materialize
#print axioms DigestInput.alignment
#print axioms DigestInput.snakeReturn
#print axioms DigestInput.gasWord
#print axioms DigestInput.sameStream
#print axioms DigestInput.stop
#print axioms DigestInput.oldFees
#print axioms DigestInput.original
#print axioms DigestInput.returned
#print axioms DigestInput.twoChunks
#print axioms DigestInput.reloaded
#print axioms DigestInput.savings
#print axioms DigestInput.repeated
#print axioms DigestInput.paired
#print axioms DigestInput.mixedReturn
#print axioms DigestInput.cachedBound
#print axioms DigestInput.pairedBound
#print axioms DigestInput.twiceGas
#print axioms DigestInput.fullBill
#print axioms DigestInput.finalStep
#print axioms DigestInput.tight
#print axioms DigestInput.consumed
#print axioms DigestInput.funded
#print axioms DigestInput.cut
#print axioms DigestInput.planned
#print axioms DigestInput.payload
#print axioms DigestInput.registered
#print axioms DigestInput.again
#print axioms DigestInput.sequenceFees
#print axioms DigestInput.replay
#print axioms DigestInput.repeatedCharge
#print axioms DigestInput.keyLength
#print axioms DigestInput.warmSuffix
#print axioms DigestInput.primed
#print axioms DigestInput.primedBound
#print axioms DigestInput.unpaidLoad
#print axioms DigestInput.preludeFees
