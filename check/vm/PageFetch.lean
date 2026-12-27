import PageChain
namespace CellFetch
open PageChain SelectPage PrefixTable
abbrev Next := Stack → Nat → Option Receipt
abbrev Frag := Option (Nat × Nat)
abbrev Block := List Nat × Frag

def refuse (g u c : Nat) : Option Receipt :=
  some (if g < u+26 then out (u+26) else if g < u+76 then out (u+76) else (c,u+76,[some 0]))

-- A dangling FF followed by n additional bits left aligned in byte b.
def finish (v g : Nat) (k : Next) (z : Frag) (s : Stack) (u : Nat) : Option Receipt :=
  match z with
  | none => k s u
  | some (n,b) =>
    if n < 8 ∧ b < 256 ∧ fetch (0xff0000+b*256) v (8+n) = some (26,false)
    then refuse g u 6 else none

def cell (v g : Nat) (k : Next) (z : Frag) : List Nat → Next
  | [],s,u => finish v g k z s u
  | [_],_,_ => none
  | a::b::more,s,u => do
    let op ← takeStep v a b (more ++ if z.isSome then [255] else []) s
    if g < u+26 then return out (u+26)
    match op with
    | .done c => return (c,u+26,s)
    | .page f t =>
      if f = 0 then cell v g k z more t (u+26)
      else if g < u+76 then return out (u+76)
      else return (f,u+76,[some 0])

def leave (g : Nat) : Next := fun s u => some (if g < u+5 then out (u+5) else (0,u+5,s))
def jump (g : Nat) (k : Next) : Next := fun s u =>
  if g < u+10 then some (out (u+10))
  else if g < u+110 then some (out (u+110))
  else k s (u+110)

def run (v g : Nat) : List Block → Next
  | [] => leave g
  | (xs,z)::rest => cell v g (if rest.isEmpty then leave g else jump g (run v g rest)) z xs

theorem single (v g : Nat) (xs : List Nat) (s : Stack) (u : Nat) :
    run v g [(xs,none)] s u = eval v g xs s u := by
  induction xs,s,u using PageChain.eval.induct <;>
    simp only [run,List.isEmpty,ite_true,cell,finish,leave,eval,Option.isSome,
      Bool.false_eq_true,ite_false,List.append_nil] at * <;> simp_all
  congr 1

theorem within {xs s t n} (ok : Good xs s t n) (v g u : Nat) (k : Next) (z : Frag)
    (tail : List Nat) (paid : u ≤ g) :
    cell v g k z (xs ++ tail) s u =
      if g < u+26*n then some (out (unpaid g u)) else cell v g k z tail t (u+26*n) := by
  induction ok generalizing u with
  | nil => simp [Nat.not_lt.mpr paid]
  | @stay xs s t n h ih | @pop xs s t n h ih =>
    simp only [List.cons_append,cell,pageStep _ 0 _ _ (by decide),pageStep _ 240 _ _ (by decide)]
    by_cases l : g < u+26
    · have eq : unpaid g u = u+26 := by unfold unpaid;omega
      simp [l,show g < u+26*(n+1) by omega,eq]
    · have eq : unpaid g (u+26) = unpaid g u := by unfold unpaid;omega
      simp [l,result,top,error,ih (u+26) (by omega),eq,show u+26*(n+1) = u+26+26*n by omega]

theorem truncated (v g u n b : Nat) (k : Next) (s : Stack) (hn : n < 8) (hb : b < 256) :
    finish v g k (some (n,b)) s u = refuse g u 6 := by
  simp [finish,hn,hb,cost _ _ _ (by omega : 0xff0000 ≤ 0xff0000+b*256) (by omega),
    show ¬16 ≤ 8+n by omega]

theorem splitFF {xs s t n} (ok : Good xs s t n) (v g u r b : Nat)
    (rest : List Block) (paid : u ≤ g) (hr : r < 8) (hb : b < 256) :
    run v g ((xs,some (r,b))::rest) s u =
      if g < u+26*n then some (out (unpaid g u)) else refuse g (u+26*n) 6 := by
  rw [run]
  have h := within ok v g u (if rest.isEmpty then leave g else jump g (run v g rest))
    (some (r,b)) [] paid
  rw [List.append_nil,cell.eq_1,truncated _ _ _ _ _ _ _ hr hb] at h
  exact h

theorem cross {xs s t n} (ok : Good xs s t n) (v g u : Nat)
    (rest : List Block) (ne : rest ≠ []) (paid : u ≤ g) :
    run v g ((xs,none)::rest) s u =
      if g < u+26*n then some (out (unpaid g u))
      else if g < u+26*n+10 then some (out (u+26*n+10))
      else if g < u+26*n+110 then some (out (u+26*n+110))
      else run v g rest t (u+26*n+110) := by
  rw [run]
  have h := within ok v g u (jump g (run v g rest)) none [] paid
  rw [List.append_nil,cell.eq_1] at h
  simp only [show rest.isEmpty = false from by cases rest <;> simp_all,Bool.false_eq_true,ite_false]
  exact h

inductive Through : List Block → Stack → Stack → Nat → Prop where
  | nil (s) : Through [] s s 0
  | cons {xs s t n ys r f} : Good xs s t n → Through ys t r f →
      Through ((xs,none)::ys) s r (26*n+110+f)

theorem resume {ys s t f} (p : Through ys s t f) (v g u : Nat) (rest : List Block)
    (ne : rest ≠ []) (paid : u+f ≤ g) :
    run v g (ys ++ rest) s u = run v g rest t (u+f) := by
  induction p generalizing u with
  | nil => simp
  | @cons xs s t n ys r f h _ ih =>
    rw [List.cons_append,cross h _ _ _ _ (by simp [ne]) (by omega)]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ih _ (by omega)]
    congr 1;omega

theorem depleted {ys s t f} (p : Through ys s t f) (v g u : Nat) (rest : List Block)
    (ne : rest ≠ []) (paid : u ≤ g) (short : g < u+f) :
    ∃ w, g < w ∧ w ≤ u+f ∧ run v g (ys ++ rest) s u = some (out w) := by
  induction p generalizing u with
  | nil => omega
  | @cons xs s t n ys r f h _ ih =>
    rw [List.cons_append,cross h _ _ _ _ (by simp [ne]) paid]
    split
    · exact ⟨_,by unfold unpaid;omega,by unfold unpaid;omega,rfl⟩
    split
    · exact ⟨_,by omega,by omega,rfl⟩
    split
    · exact ⟨_,by omega,by omega,rfl⟩
    obtain ⟨w,a,b,c⟩ := ih (u+26*n+110) (by omega) (by omega)
    exact ⟨w,a,by omega,c⟩

theorem threshold {ys s t f} (p : Through ys s t f) (v g u : Nat) (paid : u ≤ g) :
    run v g (ys ++ [([],none)]) s u = some (0,u+f+5,t) ↔ u+f+5 ≤ g := by
  by_cases h : u+f ≤ g
  · rw [resume p _ _ _ _ (by simp) h,single,eval]
    split <;> simp [out] <;> omega
  obtain ⟨w,_,_,e⟩ := depleted p v g u [([],none)] (by simp) paid (by omega)
  rw [e]
  simp [out];omega

theorem noJoin (v g u : Nat) (s : Stack) (a b : List Block) :
    run v g (([],some (0,0))::a) s u = run v g (([],some (0,0))::b) s u := by
  simp only [run,cell.eq_1,truncated _ _ _ 0 0 _ _ (by decide) (by decide)]

-- Derive the price and the carried stack directly from the complete cells.
def scan : List Nat → Stack → Option (Stack × Nat)
  | [],s => some (s,0)
  | 255::0::xs,s => (scan xs s).map (fun (t,n) => (t,n+1))
  | 255::240::xs,some 0::s => (scan xs s).map (fun (t,n) => (t,n+1))
  | _,_ => none

theorem scanned (xs : List Nat) (s t : Stack) (n : Nat) :
    scan xs s = some (t,n) ↔ Good xs s t n := by
  constructor
  · induction xs,s using scan.induct generalizing t n with
    | case1 s => simp [scan];intro h j;subst t;subst n;exact .nil _
    | case2 xs s ih =>
      simp [scan];rintro k j h rfl rfl;exact .stay (ih _ _ h)
    | case3 xs s ih =>
      simp [scan];rintro k j h rfl rfl;exact .pop (ih _ _ h)
    | case4 xs s no no' no'' => rw [scan] <;> simp_all
  · intro h;induction h <;> simp [scan, *]

def price : List Block → Stack → Option (Stack × Nat)
  | [],s => some (s,0)
  | (xs,none)::rest,s => do
    let (t,n) ← scan xs s
    let (r,f) ← price rest t
    return (r,26*n+110+f)
  | _,_ => none

theorem measured (xs : List Block) (s t : Stack) (n : Nat) :
    price xs s = some (t,n) ↔ Through xs s t n := by
  constructor
  · induction xs generalizing s t n with
    | nil => simp [price];intro h j;subst t;subst n;exact .nil _
    | cons x xs ih =>
      rcases x with ⟨bs,_|z⟩
      · simp [price,Option.bind_eq_some_iff]
        rintro a b h c j p rfl rfl
        exact .cons ((scanned _ _ _ _).mp h) (ih _ _ _ p)
      · simp [price]
  · intro h;induction h with
    | nil => rfl
    | cons a _ ih => simp [price,(scanned _ _ _ _).mpr a,ih]

theorem budget {xs : List Block} {s t : Stack} {f : Nat} (h : price xs s = some (t,f)) (v g : Nat) :
    run v g (xs ++ [([],none)]) s 0 = some (0,f+5,t) ↔ f+5 ≤ g := by
  simpa using threshold ((measured _ _ _ _).mp h) v g 0 (by omega)

theorem lastCut {xs : List Block} {s t : Stack} {f : Nat} (h : price xs s = some (t,f)) (v g : Nat)
    (paid : f ≤ g) (r b : Nat) (hr : r < 8) (hb : b < 256) (rest : List Block) :
    run v g (xs ++ ([],some (r,b))::rest) s 0 = refuse g f 6 := by
  rw [resume ((measured _ _ _ _).mp h) _ _ _ _ (by simp) (by omega),Nat.zero_add,
    run,cell.eq_1,truncated _ _ _ _ _ _ _ hr hb]

#guard run 16 9 [([],none),([],none)] [] 0 == some (14,10,[some 10])
#guard run 17 10 [([],none),([],none)] [] 0 == some (14,110,[some 110])
#guard run 16 110 [([],none),([],none)] [] 0 == some (14,115,[some 115])
#guard run 17 115 [([],none),([],none)] [] 0 == some (0,115,[])
#guard run 16 76 [([],some (0,0)),([0],none)] [] 0 == some (6,76,[some 0])
#guard run 17 75 [([],some (7,240)),([0],none)] [some 0] 0 == some (14,76,[some 76])
#guard run 16 162 [([255,240],none),([219,49],none)] [some 0,none] 0 == some (1,162,[none])
#guard run 17 26 [([219,48],none),([],some (0,0))] [] 0 == some (0,26,[])
end CellFetch
#print axioms CellFetch.single
#print axioms CellFetch.within
#print axioms CellFetch.truncated
#print axioms CellFetch.splitFF
#print axioms CellFetch.cross
#print axioms CellFetch.resume
#print axioms CellFetch.depleted
#print axioms CellFetch.threshold
#print axioms CellFetch.noJoin
#print axioms CellFetch.scanned
#print axioms CellFetch.measured
#print axioms CellFetch.budget
#print axioms CellFetch.lastCut
