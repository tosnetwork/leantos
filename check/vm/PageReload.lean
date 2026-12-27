import PageFetch
namespace Warm
open PrefixTable PageChain CellFetch
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev Key := Nat
abbrev Op := Fin 3 × Key
def code (ops : List Op) := ops.flatMap fun a => [136+a.1.val,48]
def refs (ops : List Op) (k : Key) := ops.map Prod.snd ++ [k]

-- The table lookups are on the high byte with lower bits zeroed.
theorem fetch18 (v b : Nat) (h : b = 48 ∨ b = 136 ∨ b = 137 ∨ b = 138) :
    fetch (b*65536) v 8 = some (18,true) := by
  have t : ∀ n : Fin 4, let x := [48,136,137,138][n.val]!
       find (x*65536) = some ⟨x*65536,(x+1)*65536,true,8,0⟩ := by decide +kernel
  unfold fetch
  rcases h with rfl|rfl|rfl|rfl
  · rw [show find (48*65536) = some ⟨48*65536,49*65536,true,8,0⟩ from t 0]
    simp [Machine.decode]
  · rw [show find (136*65536) = some ⟨136*65536,137*65536,true,8,0⟩ from t 1]
    simp [Machine.decode]
  · rw [show find (137*65536) = some ⟨137*65536,138*65536,true,8,0⟩ from t 2]
    simp [Machine.decode]
  · rw [show find (138*65536) = some ⟨138*65536,139*65536,true,8,0⟩ from t 3]
    simp [Machine.decode]

def decode (f : Nat → Option (Nat × Bool)) : List Nat → List Key → Option (List Op × Key)
  | [],[k] => some ([],k)
  | a::48::bs,j::rs => do
    if h : 136 ≤ a ∧ a < 139 then
      let some (18,true) := f a | none
      let some (18,true) := f 48 | none
      let (ops,k) ← decode f bs rs
      return ((⟨a-136,by omega⟩,j)::ops,k)
    else none
  | _,_ => none

theorem read (f : Nat → Option (Nat × Bool)) (yes : ∀ b, b = 48 ∨ b = 136 ∨ b = 137 ∨ b = 138 → f b = some (18,true)) (ops : List Op) (k : Key) :
    decode f (code ops) (refs ops k) = some (ops,k) := by
  induction ops with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨i,x⟩
    change decode f ((136+i.val)::48::code as) (x::refs as k) = _
    have r : 136+i.val = 48 ∨ 136+i.val = 136 ∨ 136+i.val = 137 ∨ 136+i.val = 138 := by omega
    simp [decode,yes _ r,yes 48 (by simp),show 136+i.val < 139 by omega,ih]

def fee (cache : List Key) (k : Key) := if k ∈ cache then 25 else 100
def seen (ops : List Op) := ops.filterMap fun (i,j) => if i = 0 then none else some j
def bill : List Op → List Key → List Nat × List Key
  | [],c => ([],c)
  | (i,j)::ops,c =>
    let (fees,d) := bill ops (if i = 0 then c else j::c)
    (18 :: (if i = 0 then [] else [fee c j]) ++ 18 :: fees,d)

theorem registered (ops : List Op) (cache : List Key) (k : Key) :
    k ∈ (bill ops cache).2 ↔ k ∈ cache ∨ k ∈ seen ops := by
  induction ops generalizing cache with
  | nil => simp [bill,seen]
  | cons a ops ih =>
    rcases a with ⟨i,j⟩
    by_cases h : i = 0
    · simp [bill,seen,h,ih]
    · simp [bill,h,ih,seen];simp [or_assoc,or_left_comm]

theorem warm (ops : List Op) (cache : List Key) (k : Key) :
    fee (bill ops cache).2 k = 25 ↔ k ∈ cache ∨ k ∈ seen ops := by
  rw [←registered];unfold fee;split <;> simp_all

def charge (g : Nat) (k : Nat → Option Receipt) : List Nat → Nat → Option Receipt
  | [],u => k u
  | x::xs,u => if g < u+x then some (out (u+x)) else charge g k xs (u+x)

theorem enough (g u : Nat) (k : Nat → Option Receipt) (xs : List Nat) (h : u+xs.sum ≤ g) :
    charge g k xs u = k (u+xs.sum) := by
  induction xs generalizing u with
  | nil => simp [charge]
  | cons x xs ih => simp only [List.sum_cons] at *;rw [charge,ite_eq_right (by omega),ih _ (by omega),Nat.add_assoc]

theorem short (g u : Nat) (k : Nat → Option Receipt) (xs : List Nat) (h : g < u+xs.sum) (ok : u ≤ g) :
    ∃ n, g < n ∧ n ≤ u+xs.sum ∧ charge g k xs u = some (out n) := by
  induction xs generalizing u with
  | nil => simp at h;omega
  | cons x xs ih =>
    simp only [List.sum_cons] at *
    rw [charge];split
    · exact ⟨_,by omega,by omega,rfl⟩
    obtain ⟨n,a,b,c⟩ := ih (u+x) (by omega) (by omega)
    exact ⟨n,a,by omega,c⟩

def table (v b : Nat) := fetch (b*65536) v 8
def entry (v g : Nat) (bytes keys cache : List Nat) (s : Stack) (child : List Nat) : Option Receipt := do
  let (ops,k) ← decode (table v) bytes keys
  let (fs,c) := bill ops cache
  charge g (fun u => charge g (eval v g child s) [10,fee c k] u) fs 0

def cost (ops : List Op) (cache : List Key) := (bill ops cache).1.sum

theorem loaded (ops : List Op) (cache : List Key) (k : Key) :
    fee (bill ops cache).2 k = if k ∈ cache ∨ k ∈ seen ops then 25 else 100 := by
  by_cases h : k ∈ (bill ops cache).2
  · simp [fee,h,(registered _ _ _).mp h]
  · have u := mt (registered ops cache k).mpr h
    simp [fee,h,u]

def price (ops : List Op) (cache : List Key) (k : Key) :=
  cost ops cache + 10 + (if k ∈ cache ∨ k ∈ seen ops then 25 else 100)

theorem arrive (v g : Nat) (ops : List Op) (k : Key) (cache : List Key) (s : Stack)
    (child : List Nat) (ok : cost ops cache ≤ g) :
    entry v g (code ops) (refs ops k) cache s child =
      if g < cost ops cache + 10 then some (out (cost ops cache+10))
      else if g < price ops cache k then some (out (price ops cache k))
      else eval v g child s (price ops cache k) := by
  unfold entry
  rw [read (table v) (fetch18 v)]
  simp only [Option.bind_eq_bind, Option.bind]
  rw [enough _ 0 _ _ (by simpa [cost] using ok),Nat.zero_add]
  simp only [charge,loaded,price,cost]
  rfl

theorem early (v g : Nat) (ops : List Op) (k : Key) (cache : List Key) (s : Stack)
    (child : List Nat) (low : g < cost ops cache) :
    ∃ n, g < n ∧ n ≤ cost ops cache ∧
      entry v g (code ops) (refs ops k) cache s child = some (out n) := by
  unfold entry
  rw [read (table v) (fetch18 v)]
  simp only [Option.bind_eq_bind, Option.bind]
  have z := short g 0 (fun u => charge g (eval v g child s) [10,fee (bill ops cache).2 k] u) (bill ops cache).1 (by simpa [cost] using low) (by omega)
  simpa only [Nat.zero_add,cost] using z

theorem emptyChild (v g : Nat) (ops : List Op) (k : Key) (cache : List Key) (s : Stack) :
    entry v g (code ops) (refs ops k) cache s [] = some (0,price ops cache k+5,s)
      ↔ price ops cache k+5 ≤ g := by
  have a : cost ops cache + 10 ≤ price ops cache k := Nat.le_add_right _ _
  by_cases ok : cost ops cache ≤ g
  · rw [arrive _ _ _ _ _ _ _ ok,eval]
    split
    · simp [out];omega
    split
    · simp [out];omega
    split <;> simp [out] <;> omega
  obtain ⟨n,_,_,e⟩ := early v g ops k cache s [] (by omega)
  rw [e];simp [out];omega

theorem cold (v g : Nat) (s : Stack) (k : Key) (xs : List Nat) :
    entry v g [] [k] [] s xs = CellFetch.run v g [([],none),(xs,none)] s 0 := by
  have h := arrive v g [] k [] s xs (by simp [cost,bill])
  rw [CellFetch.cross (.nil s) _ _ _ _ (by simp) (by omega),CellFetch.single]
  simpa [price,seen,cost,bill,code,refs] using h

theorem saved (ops : List Op) (cache : List Key) (k l : Key)
    (hit : k ∈ cache ∨ k ∈ seen ops) (miss : ¬(l ∈ cache ∨ l ∈ seen ops)) :
    price ops cache k + 75 = price ops cache l := by
  simp [price,hit,miss,Nat.add_assoc]

#guard entry 16 170 [137,48] [0,0] [] [] [] == some (14,171,[some 171])
#guard entry 16 171 [137,48] [0,0] [] [] [] == some (14,176,[some 176])
#guard entry 17 176 [138,48] [0,0] [] [none] [] == some (0,176,[none])
#guard entry 17 176 [137,48] [1,0] [] [] [] == some (14,246,[some 246])
#guard entry 17 251 [137,48] [1,0] [] [] [] == some (0,251,[])
#guard entry 17 151 [136,48] [0,0] [] [] [] == some (0,151,[])
#guard entry 17 237 [137,48,138,48] [0,0,0] [] [] [] == some (0,237,[])
#guard entry 16 40 [] [0] [0] [] [] == some (0,40,[])
#guard entry 16 40 [] [0] [] [] [] == some (14,110,[some 110])
#guard entry 16 247 [137,48] [0,0] [] [] [255,1] == some (6,247,[some 0])
end Warm
#print axioms Warm.fetch18
#print axioms Warm.read
#print axioms Warm.registered
#print axioms Warm.warm
#print axioms Warm.enough
#print axioms Warm.short
#print axioms Warm.loaded
#print axioms Warm.arrive
#print axioms Warm.early
#print axioms Warm.emptyChild
#print axioms Warm.cold
#print axioms Warm.saved
