import DynamicCommand
namespace TupleCommand
open Machine.Tuples
def target (n i : Nat) (empty : Bool) := if i < n ∨ empty then n else i + 1
def pay (base extra g f : Nat) :=
  if g < base then (14,base)
  else if f = 0 then
    let used := base + extra
    if g < used then (14,used)
    else let total := used + 5
         if g < total then (14,total) else (f,total)
  else
    let used := base + 50
    if g < used then (14,used) else (f,used)
def price (op : Nat) := if op ≥ 256 then 18 else 26
def encode (size gas code : Nat) := size * 1000000 + gas * 100 + code
def pad : Nat → List Nat → List Nat
  | 0,xs => xs
  | k+1,xs => pad k (xs ++ [1000])

theorem padExact (k : Nat) (xs : List Nat) : pad k xs = xs ++ List.replicate k nil := by
  induction k generalizing xs with
  | zero => simp [pad]
  | succ k ih => simp [pad,ih,List.replicate_succ,nil]

def write (n i v : Nat) :=
  let len := target n i (v == 1000)
  (pad (len-n) (List.range n)).set i v

theorem writeExact (n i v : Nat) (h : i < n ∨ v ≠ nil) :
    write n i v = update (List.range n) i v := by
  by_cases a : i < n
  · rw [old _ _ _ (by simpa)]
    simp [write,target,a,pad]
  · have ne : v ≠ nil := h.resolve_left a
    simp [write,target,a,padExact,update,ne,show v ≠ 1000 from ne]

theorem targetSafe (n i : Nat) (e : Bool) (hn : n ≤ 255) (hi : i < 255) :
    n ≤ target n i e ∧ target n i e ≤ 255 := by
  unfold target
  split <;> omega

def rawBody (k n i v : Nat) (absent : Bool) : Trial :=
  let items := List.range n
  match k with
  | 0 =>
    if i > n then (2,0,[]) else
    (0,i,List.range (n-i) ++ wrap ((List.range i).map (fun j => n-i+j)))
  | 1 | 6 =>
    if i ≥ n ∧ k = 1 then (5,0,[]) else (0,0,[if i < n then i else 1000])
  | 2 | 3 | 4 =>
    if (k = 2 ∧ n ≠ i) ∨ (k = 3 ∧ n < i) ∨ (k = 4 ∧ n > i) then (7,0,[])
    else let len := if k = 4 then n else i
         (0,len,List.range len ++ if k = 4 then [n] else [])
  | 8 => (0,0,[n])
  | 11 => if n = 0 then (7,0,[]) else (0,0,[n-1])
  | 13 => if n = 0 then (7,0,[]) else (0,items.dropLast.length,wrap items.dropLast ++ [n-1])
  | 12 => if n = 255 then (7,0,[]) else (0,(items ++ [v]).length,wrap (items ++ [v]))
  | 5 | 7 =>
    if i ≥ n ∧ k = 5 then (5,0,[])
    else if i ≥ n ∧ v = 1000 then (0,0,if absent then [1000] else wrap items)
    else let out := write n i v
         (0,out.length,wrap out)
  | _ => (0,0,[])

def rawTyped (k n i s : Nat) : Trial :=
  let absent := decide (s = 1 ∨ s = 5)
  let v := if s ≥ 4 then 1000 else 777
  if i > 255 ∨ (i = 255 ∧ (k = 1 ∨ k = 5 ∨ k = 6 ∨ k = 7)) then (5,0,[])
  else if k = 9 then (0,0,[if s = 2 ∨ absent then 1001 else n])
  else if k = 10 then (0,0,[if s = 2 ∨ absent then 0 else 1001])
  else if s = 2 ∨ (absent ∧ k ≠ 6 ∧ k ≠ 7) then (7,0,[])
  else rawBody k n i v absent

theorem suffix (i n : Nat) (h : i ≤ n) :
    (List.range n).drop (n-i) = (List.range i).map (fun j => n-i+j) := by
  have e := List.range_add (n:=n-i) (m:=i)
  rw [Nat.sub_add_cancel h] at e
  rw [e,List.drop_append_of_le_length (by simp)]
  simp

theorem readExact (i n : Nat) :
    (List.range n)[i]?.getD nil = if i < n then i else 1000 := by
  by_cases h : i < n
  · simp [h]
  · simp [h,nil]

theorem typedExact (k n i s : Nat) (bound : k ≤ 13) (hn : n ≤ 255) :
    rawTyped k n i s = typed k n i s := by
  have codes : (k = 1 ∨ 5 ≤ k ∧ k ≤ 7) ↔ (k = 1 ∨ k = 5 ∨ k = 6 ∨ k = 7) := by omega
  simp only [rawTyped,typed,codes,truth,decide_eq_true_eq,show (s = 2 ∨ s = 1 ∨ s = 5) ↔ ((s = 1 ∨ s = 5) ∨ s = 2) by omega]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i h₁ h₂ h₃ h₄
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [rawBody,List.length_dropLast,List.length_range,List.length_append,List.length_singleton]
  · by_cases h : i ≤ n
    · simp [Nat.not_lt.mpr h,h,List.take_range,suffix i n h]
    · simp [h,show i > n by omega]
  · by_cases h : i < n <;> simp [h,show i ≥ n ↔ ¬i < n by omega]
  · by_cases h : n = i <;> simp [h]
  · by_cases h : i ≤ n
    · simp [h,Nat.not_lt.mpr h,List.take_range]
    · simp [h,show n < i by omega]
  · by_cases h : n ≤ i <;> simp [h,show n > i ↔ ¬n ≤ i by omega]
  · by_cases h : i < n
    · rw [writeExact _ _ _ (.inl h),old _ _ _ (by simpa)]
      simp [h,Nat.not_le.mpr h,nil]
    · simp [h,show i ≥ n by omega]
  · simp [readExact]
  · simp only [show (7:Nat) ≠ 5 by decide,and_false,↓reduceIte,decide_eq_true_eq]
    by_cases h : i ≥ n ∧ (if s ≥ 4 then 1000 else 777) = 1000
    · simp [nil,h]
    · rw [writeExact _ _ _ (by unfold nil;omega)]
      simp [nil]
  · split <;> split <;> first | rfl | omega
  · by_cases h : n = 255
    · simp [h]
    · simp [h,show n < 255 by omega,nil]
  · split <;> split <;> first | rfl | omega

def treeCase (op n s : Nat) : Trial :=
  let p := if op < 192 then op-176 else op-192
  if s = 2 ∨ s = 1 ∨ s = 5 then (7,0,[])
  else if p%4 ≥ n ∨ p/4%4 ≥ n ∨ (op ≥ 192 ∧ p/16 ≥ n) then (5,0,[])
  else (0,0,[p])

def insert (op n arg s : Nat) : Trial :=
  if n < 1 + op/2%2 then (2,0,[])
  else if s = 1 ∨ s = 5 then (7,0,[])
  else
    let xs := if n = 2 then [777] else []
    let i := xs.length - op/2%2
    let ys := if (arg = 0) ↔ (op%2 = 1) then
      let zs := xs.insertIdx i 1000
      if op ≥ 164 then zs.insertIdx i 1000 else zs
    else xs
    (0,0,ys ++ [arg])

def raw (op n arg s : Nat) : Trial :=
  if op = 256 then (0,0,[1000])
  else if op = 0 ∧ s = 3 then (0,0,[1002,1003])
  else if s = 3 then (2,0,[])
  else if op = 257 then (0,0,[if s = 1 ∨ s = 5 then 1001 else 0])
  else if op ≥ 176 then treeCase op n s
  else if op ≥ 160 then insert op n arg s
  else rawTyped (if op < 128 then op/16 else op-128) n (if op < 128 then op%16 else arg) s

def supported (op n s : Nat) :=
  (op ≤ 141 ∨ 160 ≤ op ∧ op ≤ 167 ∨ 176 ≤ op ∧ op ≤ 257) ∧ n ≤ 255 ∧ s ≤ 5 ∧
  (160 ≤ op → s ≤ 3) ∧ (160 ≤ op ∧ op < 176 → n ≤ 2)

theorem treeExact (op n s : Nat) (lo : 176 ≤ op) (hi : op < 256) (sh : s < 3) :
    treeCase op n s = (if s ≠ 0 then (7,0,[]) else
    if (digits op).all (· < n) then (0,0,[number 0 (digits op)]) else (5,0,[])) := by
  have h := code op lo hi
  unfold treeCase
  by_cases p : op < 192
  · simp [digits,p] at *
    simp [number] at *
    grind
  · simp [digits,p] at *
    simp [number] at *
    grind

theorem insertExact (op n arg s : Nat) (hn : n ≤ 2) (hs : s ≤ 3) :
    insert op n arg s =
    (let rotate := op%4 ≥ 2
     if n = 0 ∨ (rotate ∧ n < 2) then (2,0,[])
     else if s = 1 then (7,0,[])
     else
       let zeros := if (arg = 0) ↔ (op%2 = 1) then List.replicate (if op ≥ 164 then 2 else 1) nil else []
       let rest := if n = 2 then [777] else []
       (0,0,(if rotate then zeros ++ rest else rest ++ zeros) ++ [arg])) := by
  have eq : op/2%2 = if op%4 ≥ 2 then 1 else 0 := by split <;> omega
  have sn : s ≠ 5 := by omega
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> by_cases rot : op%4 ≥ 2 <;>
    simp [insert,eq,sn,rot] <;> repeat' first | rfl | split

set_option maxHeartbeats 800000 in
theorem rawExact (op n arg s : Nat) (ok : supported op n s) :
    raw op n arg s = trial op n arg s := by
  unfold supported at ok
  simp only [raw,trial]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · simp [show s ≠ 5 by omega,truth]
  split
  · exact treeExact op n s (by omega) (by omega) (by omega)
  split
  · exact insertExact op n arg s (by omega) (by omega)
  have hk : (if op < 128 then op/16 else op-128) ≤ 13 := by split <;> omega
  rw [typedExact _ _ _ _ hk ok.2.1]
  by_cases h : op < 128 <;> simp [h,show op ≥ 128 ↔ ¬op < 128 by omega]

def sound (t : Trial) :=
  t.1 ≤ 7 ∧ t.2.1 ≤ 255 ∧ (t.1 ≠ 0 → t.2.1 = 0) ∧ t.2.2.length ≤ 258

theorem soundTyped (k n i s : Nat) (hn : n ≤ 255) : sound (typed k n i s) := by
  unfold typed
  dsimp only
  split
  · simp [sound]
  split
  · simp [sound]
  split
  · simp [sound]
  split
  · simp [sound]
  split <;>
    repeat' first
    | (simp [sound,wrap,updateLength,nil] <;> omega)
    | split
end TupleCommand
namespace TupleCommand
open Machine.Tuples

theorem select (p : Prop) [Decidable p] (a b : Trial) (ha : sound a) (hb : sound b) :
    sound (if p then a else b) := by split <;> assumption

theorem soundTrial (op n arg s : Nat) (hn : n ≤ 255) : sound (trial op n arg s) := by
  simp only [trial]
  apply select
  · simp [sound]
  apply select
  · exact soundTyped _ _ _ _ (by decide)
  apply select
  · simp [sound]
  apply select
  · simp [sound]
  apply select
  · apply select
    · simp [sound]
    apply select <;> simp [sound]
  apply select
  · apply select
    · simp [sound]
    apply select
    · simp [sound]
    simp [sound]
    repeat' first | (simp <;> omega) | split
  apply select <;> exact soundTyped _ _ _ _ hn

def finish (base g : Nat) (t : Trial) : Trial :=
  let (code,gas) := pay base t.2.1 g t.1
  (code,gas,if code ≠ 0 then [if code = 14 then gas else 0] else t.2.2)

theorem finishExact (base g : Nat) (t : Trial) (h : sound t) :
    finish base g t = meter base g t := by
  rcases t with ⟨f,e,xs⟩
  simp only [sound] at h
  by_cases ok : f = 0
  · simp [finish,pay,meter,ok]
    repeat' first | rfl | split | omega
  · have e0 := h.2.2.1 ok
    have small : f ≠ 14 := by omega
    simp [finish,pay,meter,ok,e0]
    repeat' first | rfl | split | omega

def receipt (op n arg s g : Nat) := finish (price op) g (raw op n arg s)

theorem receiptExact (op n arg s g : Nat) (h : supported op n s) :
    receipt op n arg s g = meter (if op ≥ 256 then 18 else 26) g (trial op n arg s) := by
  rw [receipt,rawExact _ _ _ _ h,finishExact _ _ _ (soundTrial _ _ _ _ h.2.1)]
  rfl

theorem bound (op n arg s g : Nat) (h : supported op n s) :
    let r := receipt op n arg s g
    r.1 < 100 ∧ r.2.1 ≤ 286 ∧ r.2.2.length ≤ 258 := by
  have t := soundTrial op n arg s h.2.1
  rw [receiptExact _ _ _ _ _ h]
  generalize trial op n arg s = q at *
  rcases q with ⟨f,e,xs⟩
  simp only [sound] at t
  simp only [meter]
  split <;> repeat' first | (simp <;> omega) | split

theorem header (size code gas : Nat) (c : code < 100) (g : gas ≤ 286) :
    let v := encode size gas code
    v/1000000 = size ∧ v%100 = code ∧ v%1000000/100 = gas := by
  simp only [encode]
  omega
open Machine.Tuples
open DynamicCommand (Packet Report)

def wire (k : Nat) (r : Trial) : Packet :=
  (1000*k, encode r.2.2.length r.2.1 r.1) ::
    ((r.2.2.zipIdx 1).map fun (x,j) => (1000*k+j,x))

theorem keys (op n arg s g k i : Nat) (h : supported op n s) (fit : k*1000+258 < 2^64)
    (idx : i < (wire k (receipt op n arg s g)).length) : 1000*k+i < 2^64 := by
  simp [wire] at idx
  have b := bound op n arg s g h
  omega

def admits (op n s : Nat) :=
  decide ((op ≤ 141 ∨ 160 ≤ op ∧ op ≤ 167 ∨ 176 ≤ op ∧ op ≤ 257) ∧ n ≤ 255 ∧ s ≤ 5 ∧
  (160 ≤ op → s ≤ 3) ∧ (160 ≤ op ∧ op < 176 → n ≤ 2))

def entry (raw : Bool) (k idx n x y m g : Nat) : Option Packet :=
  if idx < 1024 then DynamicCommand.entry raw k idx n x y m g
  else if admits (idx-1024) n y ∧ k*1000+258 < 2^64 then
    let op := idx-1024
    some (wire k (if raw then receipt op n x y g else
      meter (if op ≥ 256 then 18 else 26) g (trial op n x y)))
  else none

theorem entryExact : entry true = entry false := by
  funext k idx n x y m g
  unfold entry
  split
  · rw [DynamicCommand.entryExact]
  split
  · rename_i h
    have ok : supported (idx-1024) n y := by unfold supported;exact of_decide_eq_true h.1
    simp [receiptExact _ _ _ _ _ ok]
  · rfl
def stream (raw : Bool) : List Nat → Report
  | [] => (.complete,[])
  | k::idx::n::x::y::m::g::xs =>
    if idx < 512 then (.outside,[])
    else if k ≥ 2^64 ∨ x ≥ 2^32 ∨ y ≥ 2^32 ∨ m ≥ 2^32 ∨ g ≥ 2^32 ∨
      (if idx < 768 then (n > 256 ∨ x > 65535) else if idx < 1024 then n > 255 else idx > 1281 ∨ n > 255 ∨ x > 256 ∨ y > 5) then (.refused,[])
    else
      match entry raw k idx n x y m g with
      | none => (.outside,[])
      | some rows =>
        let rest := stream raw xs
        (rest.1,rows ++ rest.2)
  | _ => (.refused,[])

theorem allTokens (xs : List Nat) : stream true xs = stream false xs := by
  induction xs using stream.induct true with
  | case1 => rfl
  | case6 t h1 h2 => rw [stream.eq_3,stream.eq_3] <;> assumption
  | case5 k idx n x y m g xs a b v h ih =>
    rw [stream,stream]
    simp only [a,b,↓reduceIte,←entryExact,h,ih]
  | case2 k idx n x y m g xs a => simp only [stream,a,↓reduceIte]
  | case3 k idx n x y m g xs a b => simp only [stream,a,b,↓reduceIte]
  | case4 k idx n x y m g xs a b h => simp only [stream,a,b,↓reduceIte,←entryExact,h]


theorem retained (k op n arg s m g : Nat) (ok : supported op n s) (argOk : arg ≤ 256)
    (hm : m < 2^32) (hg : g < 2^32) (fit : k*1000+258 < 2^64) (xs : List Nat) :
    stream true (k::(op+1024)::n::arg::s::m::g::xs) =
      ((stream false xs).1, wire k (meter (if op ≥ 256 then 18 else 26) g (trial op n arg s)) ++
       (stream false xs).2) := by
  have yes : admits op n s = true := decide_eq_true ok
  unfold supported at ok
  rw [allTokens,stream]
  have a : ¬op+1024 < 512 := by omega
  have b : ¬op+1024 < 768 := by omega
  have c : ¬op+1024 < 1024 := by omega
  simp only [a,b,c,↓reduceIte]
  split
  · omega
  simp [entry,yes,fit,c]
end TupleCommand

-- Valid seven-word requests share a suffix. The status belongs to the
-- projected input domain and does not classify other replay commands.
#guard DynamicCommand.rawFault 99 2 1073741824 2147483646 0 == 7
#guard DynamicCommand.rawFault 99 2 1073741824 2147483646 1 == 2
#guard DynamicCommand.receipt 99 4 2 1 0 23 == (0,23,[1,2,0,3])
#guard DynamicCommand.receipt 99 4 2 1 0 22 == (14,23,[23])
#guard TupleCommand.raw 0 0 0 3 == (0,0,[1002,1003])
#guard TupleCommand.raw 256 0 0 3 == (0,0,[1000])
#guard TupleCommand.receipt 0 0 0 3 30 == (14,31,[31])
#guard TupleCommand.receipt 0 0 0 3 31 == (0,31,[1002,1003])
#guard (TupleCommand.stream true [1,867,4,2,1,0,23,2,1024,0,0,3,0,31]).2 ==
  [(1000,42300),(1001,1),(1002,2),(1003,0),(1004,3),(2000,2003100),(2001,1002),(2002,1003)]
#guard TupleCommand.stream true [2,1024,0,0,3,0,31,3] ==
  (.refused,[(2000,2003100),(2001,1002),(2002,1003)])
