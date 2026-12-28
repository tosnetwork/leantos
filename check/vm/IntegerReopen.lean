import IntegerStack

namespace Machine.IntegerReopen
open IntegerStack IntegerDispatch IntegerPriority RefFlow

-- Keep one copy for the final CTOS. Each additional pass opens and
-- drops a slice of the very same ordinary cell.
def trace (key : Nat) : Nat → List RefFlow.Op
  | 0 => [.pay 18,.load key]
  | n+1 => [.pay 18,.pay 18,.load key,.pay 18] ++ trace key n

def charges (cache : Cache) (key n k : Nat) (extra : Bool) :=
  [18,18] ++ (if rev k then [18] else []) ++ [18,26] ++
  (if quiet k then [18] else []) ++ (if extra then [18] else []) ++
  [18,500] ++ schedule cache (trace key n) ++ [34,26]

def execute (first : Bool) (cache : Cache) (key n k op g w : Nat) (x : Int) (a : Addition) :=
  if (admission w a).1 = 0 then
    report g (charges cache key n k a.isSome) (reload first k op w (refsOf a) x (bitsOf a))
  else report g (throughAppend k) (8,[0])

variable (cache : Cache) (key n k : Nat) (extra : Bool)

theorem openings :
    (schedule cache (trace key n)).sum = 18 + tariff cache key + 79*n := by
  induction n generalizing cache with
  | zero => simp [trace,schedule]
  | succ n ih =>
    have hw : tariff (touch cache key) key = 25 := by simp [tariff,touched]
    simp [trace,schedule,ih,hw]
    omega

theorem total :
    (charges cache key n k extra ++ [5]).sum + 100 =
      sequenceGas k extra + tariff cache key + 79*n := by
  simp [charges,openings,sequenceGas]
  cases rev k <;> cases quiet k <;> cases extra <;> simp <;> omega

theorem cold (h : key ∉ cache) :
    charges cache key 0 k extra = sequenceCosts k extra := by
  simp [charges,trace,schedule,tariff,h,sequenceCosts]

theorem compatible (first : Bool) (op g w : Nat) (x : Int) (a : Addition) (h : key ∉ cache) :
    execute first cache key 0 k op g w x a = executeSequence first k op g w x a := by
  simp [execute,executeSequence,cold cache key k a.isSome h]

#print axioms openings
#print axioms total
#print axioms cold
#print axioms compatible

theorem unchangedOnOverflow (first : Bool) (op g w : Nat) (x : Int) (a : Addition)
    (h : (admission w a).1 ≠ 0) :
    execute first cache key n k op g w x a = executeSequence first k op g w x a := by
  simp [execute,executeSequence,h]

theorem paid (first : Bool) (op g w : Nat) (x : Int) (a : Addition)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x)
    (space : w + (bitsOf a).length ≤ 1023 ∧ refsOf a ≤ 4) :
    (execute first cache key n k op g w x a).1 = 0 ↔
      sequenceGas k a.isSome + tariff cache key + 79*n ≤ g+100 := by
  have ha := (admitted w a (by omega)).mpr space
  have hs := (storeLoad first k op 0 w (refsOf a) x (bitsOf a)
    hk hop parity limitW fit (by omega)).2
  simp only [execute,ha,ite_true,reload,hs,report]
  let costs := charges cache key n k a.isSome ++ [5]
  have he : costs.sum + 100 = _ := total cache key n k a.isSome
  by_cases h : 0 + costs.sum ≤ g
  · have hp := Builder.spendCovered g 0 costs h
    rw [hp,ite_eq_right (by omega)]
    simp only [true_iff]
    omega
  · have ho := spendOver g 0 costs (by omega)
    rw [ite_eq_left ho]
    simp only [reduceCtorEq,false_iff]
    omega

#guard charges [] 9 1 0 false = [18,18,18,26,18,500,18,18,100,18,18,25,34,26]
#guard (execute true [] 9 1 0 0 859 0 0 none) = (14,860,[860])
#guard (execute false [9] 9 1 0 0 785 0 0 none).1 = 0
#guard (execute false [8] 9 1 0 0 785 0 0 none) = (14,795,[795])
#guard (execute true [] 9 2 0 0 939 0 0 none).1 = 0
#print axioms unchangedOnOverflow
#print axioms paid

-- Byte-aligned, single-cell fixture. Width and operands for CFxx are
-- supplied by the initial stack. PUSHINT16 repeats the width for D7xx.
def prefixBytes (k : Nat) (extra : Bool) : List Nat :=
  [0xc8,0xce] ++ (if rev k then [1] else []) ++ [0x58,0xcf,k] ++
    (if quiet k then [0x30] else []) ++ (if extra then [0xce] else []) ++ [0xc9]

def openBytes : Nat → List Nat
  | 0 => [0xd0]
  | m+1 => 0x20 :: 0xd0 :: 0x30 :: openBytes m

def program (k op w n : Nat) (extra : Bool) :=
  prefixBytes k extra ++ openBytes n ++ [0x81,w/256,w%256,0xd7,op]

def parseOpens (key : Nat) : List Nat → Option (List RefFlow.Op × Nat × Nat)
  | [0xd0,0x81,hi,lo,0xd7,op] =>
    if hi < 128 ∧ lo < 256 ∧ op < 8 then some ([.pay 18,.load key],256*hi+lo,op) else none
  | 0x20 :: 0xd0 :: 0x30 :: rest => do
    let (ops,w,op) ← parseOpens key rest
    return ([.pay 18,.pay 18,.load key,.pay 18] ++ ops,w,op)
  | _ => none

def limit (k : Nat) (extra : Bool) := (127 - ((prefixBytes k extra).length + 6)) / 3

theorem parseTrace (op w : Nat) (hop : op < 8) (hw : w ≤ 257) :
    parseOpens key ((program k op w n extra).drop (prefixBytes k extra).length) =
      some (trace key n,w,op) := by
  unfold program
  rw [List.append_assoc,List.drop_left]
  induction n with
  | zero =>
    simp [openBytes,parseOpens,trace,hop,show w/256 < 128 by omega,
      show w%256 < 256 by omega,show 256*(w/256)+w%256 = w by omega]
  | succ m ih => simp [openBytes,parseOpens,ih,trace]

theorem openLength : (openBytes n).length = 3*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [openBytes,ih]; omega

theorem size (op w : Nat) :
    (program k op w n extra).length = (prefixBytes k extra).length + 6 + 3*n := by
  simp [program,openLength]; omega

theorem singleCell (op w : Nat) :
    8*(program k op w n extra).length ≤ 1023 ↔ n ≤ limit k extra := by
  rw [size]
  unfold limit prefixBytes
  cases rev k <;> cases quiet k <;> cases extra <;> simp <;> omega

#print axioms parseTrace
#print axioms openLength
#print axioms size
#print axioms singleCell

def decodeCell (key k : Nat) (extra : Bool) (code : List Nat) :=
  let preludeBytes := prefixBytes k extra
  if 8*code.length ≤ 1023 ∧ code.take preludeBytes.length = preludeBytes then
    parseOpens key (code.drop preludeBytes.length)
  else none

theorem openByte (b : Nat) (hb : b ∈ openBytes n) : b < 256 := by
  induction n with
  | zero => simp [openBytes] at hb; omega
  | succ m ih =>
    simp only [openBytes,List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | h <;> first | decide | exact ih h

theorem byteRange (op w b : Nat) (hk : k < 8) (hop : op < 8) (hw : w ≤ 257)
    (hb : b ∈ program k op w n extra) : b < 256 := by
  simp only [program,List.mem_append] at hb
  rcases hb with (h | h) | h
  · unfold prefixBytes at h
    cases rev k <;> cases quiet k <;> cases extra <;> simp at h <;> omega
  · exact openByte n b h
  · simp at h; omega

theorem decodeProgram (op w : Nat) (hop : op < 8) (hw : w ≤ 257) :
    decodeCell key k extra (program k op w n extra) =
      if n ≤ limit k extra then some (trace key n,w,op) else none := by
  have hp : (program k op w n extra).take (prefixBytes k extra).length = prefixBytes k extra := by
    rw [program,List.append_assoc,List.take_left]
  simp [decodeCell,hp,singleCell,parseTrace key n k extra op w hop hw]

theorem executable (first : Bool) (op g w : Nat) (x : Int) (a : Addition)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x)
    (space : w + (bitsOf a).length ≤ 1023 ∧ refsOf a ≤ 4) :
    (decodeCell key k a.isSome (program k op w n a.isSome) = some (trace key n,w,op) ∧
      (execute first cache key n k op g w x a).1 = 0) ↔
      n ≤ limit k a.isSome ∧ sequenceGas k a.isSome + tariff cache key + 79*n ≤ g+100 := by
  rw [decodeProgram key n k a.isSome op w hop (by omega),
    paid cache key n k first op g w x a hk hop parity limitW fit space]
  by_cases ok : n ≤ limit k a.isSome <;> simp [ok]

#guard limit 0 false = 38
#guard limit 6 true = 37
#guard decodeCell 0 7 true (program 7 7 256 38 true) = none
#guard parseOpens 0 [0xd0,0x81,1,0,0xd7,7] = some (trace 0 0,256,7)
#guard parseOpens 0 [0x20,0xd0,0x31,0xd0,0x81,0,8,0xd7,0] = none
#print axioms openByte
#print axioms byteRange
#print axioms decodeProgram
#print axioms executable

-- Split at a complete DUP, CTOS, DROP boundary. The first cell has a
-- single continuation reference. Its target contains the final load.
def passes : Nat → List Nat
  | 0 => []
  | m+1 => 0x20 :: 0xd0 :: 0x30 :: passes m

def firstCell (k m : Nat) (extra : Bool) := prefixBytes k extra ++ passes m
def lastCell (op w n : Nat) := openBytes n ++ [0x81,w/256,w%256,0xd7,op]
def firstLimit (k : Nat) (extra : Bool) := (127 - (prefixBytes k extra).length)/3

variable (m target : Nat)

theorem flatten (op w : Nat) :
    firstCell k m extra ++ lastCell op w n = program k op w (m+n) extra := by
  have h : passes m ++ openBytes n = openBytes (m+n) := by
    induction m with
    | zero => simp [passes]
    | succ m ih => simp [passes,Nat.succ_add,openBytes,ih]
  simp only [firstCell,lastCell,program,List.append_assoc,← h]

theorem twoCells (op w : Nat) :
    (8*(firstCell k m extra).length ≤ 1023 ∧ 8*(lastCell op w n).length ≤ 1023) ↔
      m ≤ firstLimit k extra ∧ n ≤ 40 := by
  have hp : (passes m).length = 3*m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [passes,ih]; omega
  simp only [firstCell,lastCell,List.length_append,hp,openLength,firstLimit,prefixBytes]
  cases rev k <;> cases quiet k <;> cases extra <;> simp <;> omega

def across (key target n : Nat) : Nat → List RefFlow.Op
  | 0 => .pay 10 :: .load target :: trace key n
  | m+1 => .pay 18 :: .pay 18 :: .load key :: .pay 18 :: across key target n m

theorem jumpCost (distinct : target ≠ key) :
    (schedule cache (across key target n m)).sum =
      (schedule cache (trace key (m+n))).sum + 10 + tariff cache target := by
  induction m generalizing cache with
  | zero =>
    have ht : tariff (touch cache target) key = tariff cache key := by
      simp [tariff,touched,Ne.symm distinct]
    simp [across,schedule,openings,ht]
    omega
  | succ m ih =>
    have ht : tariff (touch cache key) target = tariff cache target := by
      simp [tariff,touched,distinct]
    rw [Nat.succ_add m n]
    simp only [trace,across]
    simp only [List.cons_append,List.nil_append,schedule,List.sum_cons,ih,ht]
    omega

#print axioms flatten
#print axioms twoCells
#print axioms jumpCost

def splitCosts (cache : Cache) (key target m n k : Nat) (extra : Bool) :=
  [18,18] ++ (if rev k then [18] else []) ++ [18,26] ++
  (if quiet k then [18] else []) ++ (if extra then [18] else []) ++
  [18,500] ++ schedule cache (across key target n m) ++ [34,26]

theorem splitTotal (distinct : target ≠ key) :
    (splitCosts cache key target m n k extra ++ [5]).sum + 100 =
      sequenceGas k extra + tariff cache key + 79*(m+n) + 10 + tariff cache target := by
  have h := total cache key (m+n) k extra
  have j := jumpCost cache key n m target distinct
  simp only [splitCosts,charges,List.sum_append] at h ⊢
  omega

theorem splitPaid (first : Bool) (op g w : Nat) (x : Int) (a : Addition)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x)
    (space : w + (bitsOf a).length ≤ 1023 ∧ refsOf a ≤ 4)
    (distinct : target ≠ key) :
    (8*(firstCell k m a.isSome).length ≤ 1023 ∧ 8*(lastCell op w n).length ≤ 1023) ∧
      (admission w a).1 = 0 ∧
      (report g (splitCosts cache key target m n k a.isSome)
        (reload first k op w (refsOf a) x (bitsOf a))).1 = 0 ↔
    (m ≤ firstLimit k a.isSome ∧ n ≤ 40) ∧
      sequenceGas k a.isSome + tariff cache key + 79*(m+n) + 10 + tariff cache target ≤ g+100 := by
  rw [twoCells,(admitted w a (by omega)).mpr space]
  have hs := (storeLoad first k op 0 w (refsOf a) x (bitsOf a)
    hk hop parity limitW fit (by omega)).2
  simp only [reload,hs,report,ite_true]
  let costs := splitCosts cache key target m n k a.isSome ++ [5]
  have he : costs.sum + 100 = _ := splitTotal cache key n k a.isSome m target distinct
  by_cases h : 0 + costs.sum ≤ g
  · rw [Builder.spendCovered g 0 costs h,ite_eq_right (by omega)]
    simp only [and_true]
    omega
  · rw [ite_eq_left (spendOver g 0 costs (by omega))]
    simp only [true_and]; omega

#guard firstLimit 0 false = 40
#guard firstLimit 7 true = 39
#guard (splitCosts [] 1 2 40 40 0 false).sum + 5 = 7211
#guard (splitCosts [2] 1 2 40 40 0 false).sum + 5 = 7136
#print axioms splitTotal
#print axioms splitPaid

-- Each pair gives the passes before a jump and the target cell key.
-- The final cell has n passes and the load, with no outgoing edge.
abbrev Route := List (Nat × Nat)

def stage (key target : Nat) (rest : List RefFlow.Op) : Nat → List RefFlow.Op
  | 0 => .pay 10 :: .load target :: rest
  | p+1 => .pay 18 :: .pay 18 :: .load key :: .pay 18 :: stage key target rest p

def routeTrace (key n : Nat) : Route → List RefFlow.Op
  | [] => trace key n
  | (p,t)::xs => stage key t (routeTrace key n xs) p

def fresh (cache : Cache) (key : Nat) (xs : Route) :=
  (xs.map Prod.snd).Nodup ∧ ∀ t ∈ xs.map Prod.snd, t ≠ key ∧ t ∉ cache

def rounds (xs : Route) (n : Nat) := (xs.map Prod.fst).sum + n

theorem stageCost (rest : List RefFlow.Op) (fee : Nat) (distinct : target ≠ key)
    (absent : target ∉ cache)
    (base : ∀ c : Cache, (∀ t ∈ c, t = key ∨ t ∈ cache) →
      (schedule (touch c target) rest).sum = fee + tariff c key) :
    (schedule cache (stage key target rest m)).sum =
      fee + tariff cache key + 79*m + 110 := by
  induction m generalizing cache with
  | zero =>
    have ht : tariff cache target = 100 := by simp [tariff,absent]
    simp [stage,schedule,ht,base cache (fun _ h => Or.inr h)]
    omega
  | succ p ih =>
    have ht : tariff (touch cache key) key = 25 := by simp [tariff,touched]
    have hx : target ∉ touch cache key := by simp [touched,distinct,absent]
    have next := ih (touch cache key) hx (fun c hc => base c (by
      intro t h
      have he := hc t h
      simp [touched] at he
      exact he))
    simp only [stage,schedule,List.sum_cons,next,ht]
    omega

theorem routeCost (xs : Route) (h : fresh cache key xs) :
    (schedule cache (routeTrace key n xs)).sum =
      18 + tariff cache key + 79*rounds xs n + 110*xs.length := by
  induction xs generalizing cache with
  | nil => simp [routeTrace,openings,rounds]
  | cons pair xs ih =>
    obtain ⟨p,t⟩ := pair
    simp only [fresh,List.map_cons,List.nodup_cons] at h
    have ht := h.2 t (by simp)
    let fee := 18 + 79*rounds xs n + 110*xs.length
    have base : ∀ c : Cache, (∀ i ∈ c, i = key ∨ i ∈ cache) →
        (schedule (touch c t) (routeTrace key n xs)).sum = fee + tariff c key := by
      intro c hc
      have hn : fresh (touch c t) key xs := by
        refine ⟨h.1.2,?_⟩
        intro i hi
        have ok := h.2 i (List.mem_cons_of_mem _ hi)
        refine ⟨ok.1,?_⟩
        intro hit
        rcases (touched ..).mp hit with rfl | hm
        · exact h.1.1 hi
        · exact (hc i hm).elim ok.1 ok.2
      have same : tariff (touch c t) key = tariff c key := by
        simp [tariff,touched,Ne.symm ht.1]
      rw [ih _ hn,same]
      unfold fee
      omega
    rw [routeTrace,stageCost cache key p t _ fee ht.1 ht.2 base]
    simp [fee,rounds]
    omega

#print axioms stageCost
#print axioms routeCost

def routeCosts (cache : Cache) (key n k : Nat) (extra : Bool) (xs : Route) :=
  [18,18] ++ (if rev k then [18] else []) ++ [18,26] ++
  (if quiet k then [18] else []) ++ (if extra then [18] else []) ++
  [18,500] ++ schedule cache (routeTrace key n xs) ++ [34,26]

theorem routeTotal (xs : Route) (h : fresh cache key xs) :
    (routeCosts cache key n k extra xs ++ [5]).sum + 100 =
      sequenceGas k extra + tariff cache key + 79*rounds xs n + 110*xs.length := by
  have base := total cache key (rounds xs n) k extra
  simp only [routeCosts,charges,List.sum_append,routeCost cache key n xs h,openings] at base ⊢
  omega

def middleBytes (xs : Route) := xs.map fun p => passes p.1

theorem passesOpen (p z : Nat) : passes p ++ openBytes z = openBytes (p+z) := by
  induction p with
  | zero => simp [passes]
  | succ p ih => simp [passes,Nat.succ_add,openBytes,ih]

theorem chainBytes (xs : Route) (op w : Nat) :
    firstCell k m extra ++ (middleBytes xs).flatten ++ lastCell op w n =
      program k op w (m + rounds xs n) extra := by
  have h : (middleBytes xs).flatten ++ openBytes n = openBytes (rounds xs n) := by
    induction xs with
    | nil => simp [middleBytes,rounds]
    | cons p xs ih =>
      change (passes p.1 ++ (middleBytes xs).flatten) ++ _ = _
      rw [List.append_assoc,ih,passesOpen]
      simp [rounds,Nat.add_assoc]
  simp only [program,firstCell,lastCell,List.append_assoc,← passesOpen m (rounds xs n),← h]

theorem middleLimit (xs : Route) :
    (∀ cell ∈ middleBytes xs, 8*cell.length ≤ 1023) ↔ ∀ p ∈ xs, p.1 ≤ 42 := by
  have len (z : Nat) : (passes z).length = 3*z := by
    induction z with
    | zero => rfl
    | succ z ih => simp [passes,ih]; omega
  simp only [middleBytes,List.forall_mem_map,len]
  constructor <;> intro h p hp <;> specialize h p hp <;> omega

#guard (routeCosts [] 9 0 0 false [(0,1),(1,2)]).sum+5 = 1080
#guard (routeCosts [] 9 0 0 false [(0,1),(1,1)]).sum+5 = 1005
#guard (passes 42).length = 126
#guard (passes 43).length = 129
#print axioms routeTotal
#print axioms passesOpen
#print axioms chainBytes
#print axioms middleLimit

-- Count the fixed charges and the minimum 25 per load separately
-- from the first-access surcharge for each newly seen key.
def minimumCost (ops : List RefFlow.Op) := fixed ops + 25*(keys ops).length

theorem stageSummary (rest : List RefFlow.Op) (i : Nat) :
    minimumCost (stage key target rest m) = minimumCost rest + 35 + 79*m ∧
    (i ∈ keys (stage key target rest m) ↔
      i = target ∨ i ∈ keys rest ∨ (0 < m ∧ i = key)) := by
  induction m with
  | zero => simp [stage,minimumCost,fixed,keys]; omega
  | succ p ih =>
    simp only [stage,minimumCost,fixed,keys,List.map_cons,List.sum_cons,
      List.filterMap_cons,List.length_cons,List.mem_cons] at ih ⊢
    constructor
    · omega
    · grind

theorem traceSummary (i : Nat) :
    minimumCost (trace key n) = 43 + 79*n ∧ (i ∈ keys (trace key n) ↔ i = key) := by
  induction n with
  | zero => simp [trace,minimumCost,fixed,keys]
  | succ p ih =>
    simp [trace,minimumCost,fixed,keys] at ih ⊢
    constructor
    · omega
    · grind

theorem routeSummary (xs : Route) (i : Nat) :
    minimumCost (routeTrace key n xs) = 43 + 79*rounds xs n + 35*xs.length ∧
    (i ∈ keys (routeTrace key n xs) ↔ i = key ∨ i ∈ xs.map Prod.snd) := by
  induction xs with
  | nil => simpa [routeTrace,rounds] using traceSummary key n i
  | cons p xs ih =>
    obtain ⟨a,t⟩ := p
    rw [routeTrace]
    obtain ⟨fee,hit⟩ := stageSummary key a t (routeTrace key n xs) i
    rw [fee,hit,ih.1,ih.2]
    simp only [rounds,List.map_cons,List.sum_cons,List.length_cons,List.mem_cons]
    constructor
    · omega
    · grind

#print axioms stageSummary
#print axioms traceSummary
#print axioms routeSummary

theorem routeCache (xs : Route) (unique : cache.Nodup) :
    (collect cache (keys (routeTrace key n xs))).Perm
      (collect cache (key :: xs.map Prod.snd)) := by
  apply (List.perm_ext_iff_of_nodup (once _ _ unique) (once _ _ unique)).mpr
  intro i
  rw [allVisited,allVisited,(routeSummary key n xs i).2,List.mem_cons]

-- Charging the data key first is only a rearrangement for computing
-- the total. The schedule retains access order at every gas boundary.
theorem allKeys (xs : Route) (unique : cache.Nodup) :
    (routeCosts cache key n k extra xs ++ [5]).sum + 100 =
      sequenceGas k extra + tariff cache key + 79*rounds xs n + 10*xs.length +
        (loads (touch cache key) (xs.map Prod.snd)).sum := by
  have h := totalCost cache (routeTrace key n xs)
  have p := (routeCache cache key n xs unique).length_eq
  have a := accounting cache (key :: xs.map Prod.snd)
  have f := (routeSummary key n xs key).1
  have base := total cache key (rounds xs n) k extra
  unfold minimumCost at f
  rw [p] at h
  simp only [loads,List.sum_cons,List.length_cons,List.length_map] at a
  simp only [routeCosts,charges,List.sum_append,openings] at base ⊢
  omega

theorem sharedKey (unique : cache.Nodup) :
    (routeCosts cache key n k extra [(m,key)] ++ [5]).sum + 100 =
      sequenceGas k extra + tariff cache key + 79*(m+n) + 35 := by
  rw [allKeys cache key n k extra _ unique]
  have ht : tariff (touch cache key) key = 25 := by simp [tariff,touched]
  simp [rounds,loads,ht]

#guard (routeCosts [] 1 0 0 false [(0,1)]).sum+5 = 816
#guard (routeCosts [] 1 0 0 false [(1,1)]).sum+5 = 895
#guard (routeCosts [] 1 0 0 false [(0,2)]).sum+5 = 891
#guard schedule [] (routeTrace 1 0 [(0,1)]) = [10,100,18,25]
#guard schedule [] (routeTrace 1 0 [(1,1)]) = [18,18,100,18,10,25,18,25]
#print axioms routeCache
#print axioms allKeys
#print axioms sharedKey

theorem savings (unique : cache.Nodup) (different : target ≠ key) (coldTarget : target ∉ cache) :
    (routeCosts cache key n k extra [(m,target)] ++ [5]).sum =
      (routeCosts cache key n k extra [(m,key)] ++ [5]).sum + 75 := by
  have shared := sharedKey cache key n k extra m unique
  have freshTarget : fresh cache key [(m,target)] := by simp [fresh,different,coldTarget]
  have other := routeTotal cache key n k extra [(m,target)] freshTarget
  simp only [rounds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil] at other
  omega

#print axioms savings

-- Budgets are checked in the original execution order, even when the
-- full charge can be computed by rearranging the keys.
abbrev Ops := List RefFlow.Op

theorem sameFees (other : Cache) (ops : Ops)
    (eq : ∀ i, i ∈ cache ↔ i ∈ other) :
    schedule cache ops = schedule other ops := by
  induction ops generalizing cache other with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | pay _ | push _ => simp only [schedule,ih cache other eq]
    | load i =>
      have t : tariff cache i = tariff other i := by simp [tariff,eq]
      have e : ∀ j, j ∈ touch cache i ↔ j ∈ touch other i := by
        intro j
        simp [touched,eq]
      simp only [schedule,t,ih _ _ e]

theorem beforeFirst (ops : Ops) (unused : key ∉ keys ops) :
    schedule (touch cache key) ops = schedule cache ops := by
  induction ops generalizing cache with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | pay _ | push _ =>
      change key ∉ keys rest at unused
      simp only [schedule,ih cache unused]
    | load i =>
      change key ∉ i :: keys rest at unused
      simp only [List.mem_cons,not_or] at unused
      have t : tariff (touch cache key) i = tariff cache i := by
        simp [tariff,touched,Ne.symm unused.1]
      have e : ∀ j, j ∈ touch (touch cache key) i ↔ j ∈ touch (touch cache i) key := by
        intro j
        simp [touched,or_left_comm]
      rw [schedule,schedule,t,sameFees _ _ rest e,ih _ unused.2]

theorem afterFirst (ops : Ops) (used : key ∈ keys ops) :
    schedule (collect cache (keys ops)) =
      schedule (collect (touch cache key) (keys ops)) := by
  funext rest
  apply sameFees
  intro i
  simp only [allVisited,touched]
  grind

theorem firstAccess (left right : Ops) (coldKey : key ∉ cache) (unused : key ∉ keys left) :
    let xs := left ++ .load key :: right
    let pre := schedule cache left
    let post := schedule (touch (collect cache (keys left)) key) right
    schedule cache xs = pre ++ 100 :: post ∧
    schedule (touch cache key) xs = pre ++ 25 :: post := by
  have h : tariff (collect cache (keys left)) key = 100 := by
    simp [tariff,allVisited,unused,coldKey]
  have t : tariff (collect (touch cache key) (keys left)) key = 25 := by
    simp [tariff,allVisited,touched]
  have e : ∀ i, i ∈ touch (collect (touch cache key) (keys left)) key ↔
      i ∈ touch (collect cache (keys left)) key := by
    intro i
    simp only [touched,allVisited]
    grind
  simp only [scheduleAppend,schedule,h,t,beforeFirst cache key left unused,
    sameFees _ _ right e,and_self]

#print axioms sameFees
#print axioms beforeFirst
#print axioms afterFirst
#print axioms firstAccess

theorem accessWindow (left : Ops) (g : Nat) (coldKey : key ∉ cache) (unused : key ∉ keys left) :
    let xs := left ++ [.load key]
    let pre := (schedule cache left).sum
    (play g (touch cache key) xs []).1 = 0 ∧ (play g cache xs []).1 ≠ 0 ↔
      pre + 25 ≤ g ∧ g < pre + 100 := by
  obtain ⟨a,b⟩ := firstAccess cache key left [] coldKey unused
  simp only [ne_eq,succeeds,a,b,schedule,List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem failedAccess (left right : Ops) (g : Nat) (coldKey : key ∉ cache)
    (unused : key ∉ keys left) (paidPrefix : (schedule cache left).sum ≤ g)
    (low : g < (schedule cache left).sum + 25) :
    let xs := left ++ .load key :: right
    let pre := (schedule cache left).sum
    play g cache xs [] = (14,pre+100,[pre+100]) ∧
      play g (touch cache key) xs [] = (14,pre+25,[pre+25]) := by
  have h : tariff (collect cache (keys left)) key = 100 := by
    simp [tariff,allVisited,unused,coldKey]
  have t : tariff (collect (touch cache key) (keys left)) key = 25 := by
    simp [tariff,allVisited,touched]
  have e := beforeFirst cache key left unused
  have a := interrupted g cache left right [] key paidPrefix (by rw [h]; omega)
  have b := interrupted g (touch cache key) left right [] key (by rw [e]; assumption)
    (by rw [e,t]; assumption)
  rw [h] at a
  rw [e,t] at b
  exact ⟨a,b⟩

#guard play 34 [9] [.pay 10,.load 9] [] = (14,35,[35])
#guard play 35 [9] [.pay 10,.load 9] [] = (0,35,[])
#guard play 35 [] [.pay 10,.load 9] [] = (14,110,[110])
#guard play 110 [] [.pay 10,.load 9] [] = (0,110,[])
#print axioms accessWindow
#print axioms failedAccess
theorem splitLoad (ops : Ops) (hit : key ∈ keys ops) :
    ∃ l r : Ops, ops = l ++ .load key :: r ∧ key ∉ keys l := by
  induction ops with
  | nil => simp [keys] at hit
  | cons op rest ih =>
    by_cases h : op = .load key
    · exact ⟨[], rest, by simp [h], by simp [keys]⟩
    have hr : key ∈ keys rest := by
      cases op <;> simp_all [keys,eq_comm]
    obtain ⟨l,r,e,u⟩ := ih hr
    refine ⟨op :: l,r,by simp [e],?_⟩
    cases op <;> simp_all [keys,eq_comm]

theorem oneReduction (ops : Ops) (fresh : key ∉ cache) :
    (schedule (key :: cache) ops).sum + (if key ∈ keys ops then 75 else 0) =
      (schedule cache ops).sum := by
  rw [← show touch cache key = key :: cache by simp [touch,fresh]]
  split
  next hit =>
    obtain ⟨l,r,rfl,u⟩ := splitLoad key ops hit
    obtain ⟨a,b⟩ := firstAccess cache key l r fresh u
    rw [a,b]
    simp only [List.sum_append,List.sum_cons]
    omega
  next miss => simp [beforeFirst cache key ops miss]

theorem warmMany (ops : Ops) (added : Cache) (h : (added ++ cache).Nodup) :
    (schedule (added ++ cache) ops).sum +
      75 * (added.filter fun i => decide (i ∈ keys ops)).length = (schedule cache ops).sum := by
  induction added with
  | nil => simp
  | cons i tail ih =>
    rw [List.cons_append,List.nodup_cons] at h
    have step := oneReduction (tail ++ cache) i ops h.1
    have prev := ih h.2
    by_cases hit : i ∈ keys ops <;> simp [hit] at step ⊢ <;> omega

theorem prefixBudget (ops : Ops) (added : Cache) (h : (added ++ cache).Nodup)
    (i g : Nat) (stack : List Nat) :
    (play g (added ++ cache) (ops.take i) stack).1 = 0 ↔
      (schedule cache (ops.take i)).sum ≤
        g + 75 * (added.filter fun j => decide (j ∈ keys (ops.take i))).length := by
  rw [succeeds,← warmMany cache (ops.take i) added h]
  omega

#print axioms splitLoad
#print axioms oneReduction
#print axioms warmMany
#print axioms prefixBudget

-- Trace keys may alias both earlier preloads and the original cache.
def newKeys (added : Cache) : Cache :=
  collect [] (added.filter fun i => decide (i ∉ cache))

theorem newMember (added : Cache) (i : Nat) :
    i ∈ newKeys cache added ↔ i ∈ added ∧ i ∉ cache := by
  simp [newKeys,allVisited]

theorem normalized (added : Cache) :
    (newKeys cache added ++ collect [] cache).Nodup := by
  refine List.nodup_append.mpr ⟨once [] _ (by simp),once [] _ (by simp),?_⟩
  intro a ha b hb e
  subst b
  exact (newMember cache added a |>.mp ha).2 (by simpa [allVisited] using hb)

theorem overlapCost (added : Cache) (ops : Ops) :
    (schedule (added ++ cache) ops).sum +
      75 * ((newKeys cache added).filter fun i => decide (i ∈ keys ops)).length =
        (schedule cache ops).sum := by
  have eq : ∀ i, i ∈ added ++ cache ↔ i ∈ newKeys cache added ++ collect [] cache := by
    intro i
    by_cases h : i ∈ cache <;> simp [newMember,allVisited,h]
  rw [sameFees _ _ ops eq,warmMany _ ops _ (normalized cache added)]
  rw [sameFees (collect [] cache) cache ops (by intro i; simp [allVisited])]

theorem overlapBudget (added : Cache) (ops : Ops) (n g : Nat) (stack : List Nat) :
    (play g (added ++ cache) (ops.take n) stack).1 = 0 ↔
      (schedule cache (ops.take n)).sum ≤ g +
        75 * ((newKeys cache added).filter fun i => decide (i ∈ keys (ops.take n))).length := by
  rw [succeeds,← overlapCost cache added (ops.take n)]
  omega

#guard newKeys [1,1] [1,2,2,1] == [2]
#guard (schedule ([1,2,2,3] ++ [1,1]) [.load 1,.load 2,.load 2,.load 4]).sum == 175
#guard (schedule [1,1] [.load 1,.load 2,.load 2,.load 4]).sum == 250

#print axioms newMember
#print axioms normalized
#print axioms overlapCost
#print axioms overlapBudget

theorem unpaidSuffix (g used : Nat) (xs ys : List Nat) (start : used ≤ g) (short : g < used + xs.sum) :
    Builder.spend g used (xs ++ ys) = Builder.spend g used xs := by
  induction xs generalizing used with
  | nil =>
    simp at short; omega
  | cons x xs ih =>
    simp only [List.sum_cons] at short
    simp only [List.cons_append,Builder.spend]
    split
    · rfl
    · exact ih _ (by omega) (by omega)

theorem paidSuffix (g used : Nat) (xs ys : List Nat) (paid : used + xs.sum ≤ g) :
    Builder.spend g used (xs ++ ys) = Builder.spend g (used + xs.sum) ys := by
  induction xs generalizing used with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,← Nat.add_assoc] at paid ⊢
    rw [List.cons_append,Builder.spend,ite_eq_right (by omega),ih _ paid]

theorem shiftSpend (g used offset : Nat) (xs : List Nat) :
    Builder.spend (offset + g) (offset + used) xs = offset + Builder.spend g used xs := by
  induction xs generalizing used with
  | nil => rfl
  | cons x xs ih =>
    rw [Builder.spend,Builder.spend,Nat.add_assoc]
    split <;> split
    · rfl
    · omega
    · omega
    · exact ih _

theorem setupFailure (setup body : Ops) (g : Nat) (stack : List Nat)
    (short : g < (schedule cache setup).sum) :
    play g cache (setup ++ body) stack = play g cache setup stack := by
  have h := ArgFlow.covers (schedule cache setup) g 0
  have bad : g < Builder.spend g 0 (schedule cache setup) := by omega
  simp only [play,scheduleAppend,unpaidSuffix g 0 _ _ (Nat.zero_le _) (by simpa using short),ite_eq_left bad]

def includeSetup (cost : Nat) (result : Nat × Nat × List Nat) :=
  (result.1,cost + result.2.1,if result.1 = 0 then result.2.2 else [cost + result.2.1])

theorem setupPaid (setup body : Ops) (g : Nat) (stack : List Nat) :
    let cost := (schedule cache setup).sum
    play (cost + g) cache (setup ++ body) stack =
      includeSetup cost (play g (keys setup ++ cache) body (stack ++ emit setup)) := by
  have eq := sameFees (collect cache (keys setup)) (keys setup ++ cache) body
    (by intro i; simp [allVisited])
  dsimp only
  simp only [play,scheduleAppend,eq,emitAppend,List.append_assoc]
  rw [paidSuffix _ _ _ _ (by omega),Nat.zero_add]
  have h := shiftSpend g 0 (schedule cache setup).sum (schedule (keys setup ++ cache) body)
  rw [Nat.add_zero] at h
  rw [h]
  simp only [Nat.add_lt_add_iff_left]
  split <;> simp [includeSetup]

#guard play 99 [] [.load 2,.load 2] [7] = (14,100,[100])
#guard play 100 [] [.load 2,.load 2] [7] = (14,125,[125])
#guard play 125 [] [.load 2,.load 2] [7] = (0,125,[7])

#print axioms unpaidSuffix
#print axioms paidSuffix
#print axioms shiftSpend
#print axioms setupFailure
#print axioms setupPaid
end Machine.IntegerReopen
