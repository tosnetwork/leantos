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
end Machine.IntegerReopen
