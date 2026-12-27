-- Appended to the clean shared decision terms by decision_map.py.
open Pool
open DecisionMap (common_allowed common_delta common_fresh common_leaves common_reserve
  common_route common_spend eligible poolApply viewPool)
namespace PoolDrive
structure Row where
  op : Nat
  amount : Nat
  fee : Nat
  backing : Nat
  valid : Nat
  a : Nat
  b : Nat
  old : Nat
  credit : Nat
  paid : Nat
  out : Nat
  carry : Nat

def event (r : Row) : Event :=
  ⟨r.op,r.amount,r.fee,r.backing,decide (r.valid=1),r.a,r.b⟩

def oracle (t : State) (r : Row) :=
  gate t ⟨r.op,r.amount,r.fee,r.backing,true,r.a,r.b⟩
    (if r.valid == 1 then .accepted else .refused) true

theorem gateEq (t : State) (r : Row) : oracle t r = step t (event r) := by
  by_cases h : r.valid=1 <;> simp [oracle,gate,event,h]

def seen (a : Nat) (xs : List Nat) := xs.foldl (fun flag b => if b=a then true else flag) false

theorem scan (a : Nat) (xs : List Nat) : seen a xs = decide (a ∈ xs) := by
  have aux (flag : Bool) : xs.foldl (fun flag b => if b=a then true else flag) flag =
      (flag || decide (a ∈ xs)) := by
    induction xs generalizing flag with
    | nil => simp
    | cons b xs ih =>
      simp only [List.foldl_cons,ih]
      by_cases h : b=a
      · simp [h]
      · simp [h,Ne.symm h]
  exact aux false

def link (s t : State) := viewPool s = viewPool t ∧ s.spent.Perm t.spent

def ready (s : State) (e : Event) :=
  e.valid && (!decide (e.op=2 ∨ e.op=3) ||
    decide (common_fresh e.a e.b (seen e.a s.spent) (seen e.b s.spent) = 1))

theorem permit (s t : State) (e : Event) (h : link s t) : ready s e = eligible t e := by
  simp only [ready,scan,eligible,spends,h.2.mem_iff]

abbrev Values := Nat × Nat × Nat × Nat × Nat

def compute (v : Values) (e : Event) (ok : Bool) :=
  let (l,n,u,r,p) := v
  let a := common_allowed e.op l n u r p e.amount e.fee e.backing ok
  (a,if a=1 then
    (common_delta e.op l e.amount e.fee,n+common_leaves e.op e.amount e.fee,
      u+common_spend e.op,common_reserve e.op r,common_route p e.op)
    else v)

def push (xs : List Nat) (e : Event) (ok : Nat) :=
  if ok=1 ∧ (e.op=2 ∨ e.op=3) then xs ++ [e.a,e.b] else xs

def raw (s : State) (e : Event) :=
  let (ok,l,n,u,r,p) := compute (viewPool s) e (ready s e)
  (ok,State.mk l n u r p (push s.spent e ok))

theorem ledger (s t : State) (e : Event) (h : link s t) :
    (push s.spent e (step t e).1.toNat).Perm (step t e).2.spent := by
  unfold step
  split
  · simpa [push] using h.2
  · split
    · by_cases hs : spends e
      · simp only [push,Bool.toNat_true,spends] at hs ⊢
        simp [hs]
        exact (List.perm_append_comm.trans (List.Perm.append_left _ h.2))
      · simpa [push,← show spends e ↔ e.op=2 ∨ e.op=3 from Iff.rfl,hs] using h.2
    · simpa [push] using h.2

theorem one (s t : State) (r : Row) (h : link s t) (p : s.stage≤2)
    (lo : 1≤r.op) (hi : r.op≤6) :
    (raw s (event r)).1 = (oracle t r).1.toNat ∧ link (raw s (event r)).2 (oracle t r).2 := by
  have hp : t.stage≤2 := by
    have eq := h.1
    simp [viewPool] at eq
    omega
  have hc : compute (viewPool t) (event r) (eligible t (event r)) =
      ((step t (event r)).1.toNat,viewPool (step t (event r)).2) :=
    poolApply t (event r) hp lo hi
  simp only [raw,permit s t _ h,h.1,hc,gateEq]
  exact ⟨True.intro,rfl,ledger s t _ h⟩

def bounded (r : Row) :=
  [r.op,r.amount,r.fee,r.backing,r.valid,r.a,r.b,r.old,r.credit,r.paid,r.out,r.carry].all
    (· < 2^128)

def guard (s : State) (r : Row) := bounded r &&
  decide (r.paid<2^120 ∧ r.out<2^120 ∧ r.carry<2^120 ∧
    ¬(r.old≥2^120 ∨ r.credit≥2^120 ∨ r.paid+r.out+r.carry>r.old+r.credit) ∧
    r.a≤18446744073709551615 ∧ r.b≤18446744073709551615 ∧ r.valid≤1 ∧
    ¬(r.op<1 ∨ r.op>6 ∨ s.stage>2) ∧ ¬(s.debt≥2^120 ∨ r.amount≥2^120 ∨ r.fee≥2^120) ∧
    ¬(s.leaves>4294967296 ∨ s.held>4294967296 ∨ s.leaves+s.held>4294967296 ∨ s.index>4294967296))

def domain (s : State) (r : Row) := bounded r &&
  decide (r.paid<2^120 ∧ r.out<2^120 ∧ r.carry<2^120 ∧ r.old<2^120 ∧ r.credit<2^120 ∧
    r.paid+r.out+r.carry≤r.old+r.credit ∧ r.a<2^64 ∧ r.b<2^64 ∧ r.valid≤1 ∧
    1≤r.op ∧ r.op≤6 ∧ s.stage≤2 ∧ s.debt<2^120 ∧ r.amount<2^120 ∧ r.fee<2^120 ∧
    s.leaves+s.held≤2^32 ∧ s.index≤2^32)

theorem sameGuard (s t : State) (r : Row) (h : link s t) : guard s r = domain t r := by
  have eq := h.1
  simp [viewPool] at eq
  unfold guard domain
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem budget (s : State) (r : Row) (g : guard s r = true) :
    r.old+r.credit-r.paid-r.out-r.carry=r.old+r.credit-(r.paid+r.out+r.carry) ∧
    r.paid+r.out+r.carry<2^128 ∧ r.old+r.credit<2^128 ∧ s.leaves+s.held<2^128 ∧
    s.stage≤2 ∧ 1≤r.op ∧ r.op≤6 := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at g
  omega

def output (i ok : Nat) (s : State) (bal : Nat) :=
  [i,ok,s.debt,s.leaves,s.index,s.held,s.stage,s.spent.length,bal]

theorem printed (s t : State) (i ok b : Nat) (h : link s t) :
    output i ok s b = output i ok t b := by
  have eq := h.1
  simp [viewPool] at eq
  simp [output,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2,h.2.length_eq]

def readRow : List Nat → Option Row
  | op::a::f::b::v::x::y::l::c::p::o::k::_ => some ⟨op,a,f,b,v,x,y,l,c,p,o,k⟩
  | _ => none

theorem readShort (xs : List Nat) : readRow xs = none ↔ xs.length < 12 := by
  unfold readRow
  split
  · simp
  · rename_i h
    simp only [true_iff]
    iterate 12
      cases xs
      · simp
      rename_i x xs
    exact False.elim (h _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)

abbrev Trace := List (List Nat) × Bool × State

def runRows (native : Bool) (i : Nat) (s : State) (xs : List Nat) : Nat → Trace
  | 0 => ([],true,s)
  | n+1 =>
    match readRow xs with
    | none => ([],false,s)
    | some r =>
      if (if native then guard s r else domain s r) then
        let (ok,t) := if native then raw s (event r) else ((oracle s r).1.toNat,(oracle s r).2)
        let b := if native then r.old+r.credit-r.paid-r.out-r.carry else r.old+r.credit-(r.paid+r.out+r.carry)
        let tail := runRows native (i+1) t (xs.drop 12) n
        (output i ok t b :: tail.1,tail.2)
      else ([],false,s)

def agree (a b : Trace) := a.1=b.1 ∧ a.2.1=b.2.1 ∧ link a.2.2 b.2.2

theorem stream (n i : Nat) (s t : State) (xs : List Nat) (h : link s t) :
    agree (runRows true i s xs n) (runRows false i t xs n) := by
  induction n generalizing i s t xs with
  | zero => exact ⟨rfl,rfl,h⟩
  | succ n ih =>
    cases hr : readRow xs with
    | none => simpa [runRows,hr,agree] using h
    | some r =>
      have same := sameGuard s t r h
      cases hg : guard s r with
      | false =>
        have hd := same.symm.trans hg
        simpa [runRows,hr,hg,hd,agree] using h
      | true =>
        have hd := same.symm.trans hg
        obtain ⟨hb,_,_,_,hp,lo,hi⟩ := budget s r hg
        obtain ⟨hok,hh⟩ := one s t r h hp lo hi
        obtain ⟨rows,status,last⟩ := ih (i+1) _ _ (xs.drop 12) hh
        simp [runRows,hr,hg,hd,agree,hb,hok,printed _ _ i _ _ hh,rows,status,last]

def drive (native : Bool) : List Nat → Trace
  | l::n::u::r::p::count::xs =>
    if [l,n,u,r,p,count].all (· < 2^128) then runRows native 0 ⟨l,n,u,r,p,[]⟩ xs count
    else ([],false,⟨0,0,0,0,0,[]⟩)
  | _ => ([],false,⟨0,0,0,0,0,[]⟩)

theorem path (xs : List Nat) : agree (drive true xs) (drive false xs) := by
  unfold drive
  split
  · split
    · exact stream _ _ _ _ _ ⟨rfl,List.Perm.refl _⟩
    · exact ⟨rfl,rfl,rfl,List.Perm.refl _⟩
  · exact ⟨rfl,rfl,rfl,List.Perm.refl _⟩

theorem cursor (n : Nat) (xs : List Nat) :
    (xs.drop (12*n)).drop 12 = xs.drop (12*(n+1)) := by
  rw [List.drop_drop,Nat.mul_add,Nat.mul_one]

theorem refused (n i : Nat) (s : State) (xs : List Nat) (h : xs.length<12) :
    runRows true i s xs (n+1) = ([],false,s) := by
  simp [runRows,(readShort xs).mpr h]
end PoolDrive
#print axioms PoolDrive.gateEq
#print axioms PoolDrive.scan
#print axioms PoolDrive.permit
#print axioms PoolDrive.ledger
#print axioms PoolDrive.one
#print axioms PoolDrive.sameGuard
#print axioms PoolDrive.budget
#print axioms PoolDrive.printed
#print axioms PoolDrive.readShort
#print axioms PoolDrive.stream
#print axioms PoolDrive.path
#print axioms PoolDrive.cursor
#print axioms PoolDrive.refused

namespace PoolDrive
open Pool
def block (xs : List Nat) : Option Row :=
  match xs.take 12 with
  | [op,a,f,b,v,x,y,l,c,p,o,k] => some ⟨op,a,f,b,v,x,y,l,c,p,o,k⟩
  | _ => none

theorem width (xs : List Nat) : block xs = readRow xs := by
  iterate 12
    cases xs
    · rfl
    rename_i x xs
  rfl

def indexed (fields : List Nat) (s : State) (i : Nat) : Nat → Trace
  | 0 => ([],true,s)
  | n+1 =>
    match block (fields.drop (12*i)) with
    | none => ([],false,s)
    | some r =>
      if domain s r then
        let (ok,t) := oracle s r
        let b := r.old+r.credit-(r.paid+r.out+r.carry)
        let rest := indexed fields t (i+1) n
        ([i,ok.toNat,t.debt,t.leaves,t.index,t.held,t.stage,t.spent.length,b]::rest.1,rest.2)
      else ([],false,s)

theorem indexedEq (fields : List Nat) (s : State) (i n : Nat) :
    runRows false i s (fields.drop (12*i)) n = indexed fields s i n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp only [runRows,indexed,width,cursor,ih,output]
    cases readRow (fields.drop (12*i)) <;> rfl

theorem complete (s : State) (xs : List Nat) (n : Nat) :
    agree (runRows true 0 s xs n) (indexed xs s 0 n) := by
  rw [← indexedEq]
  simpa using stream n 0 s s xs ⟨rfl,List.Perm.refl _⟩
end PoolDrive
#print axioms PoolDrive.width
#print axioms PoolDrive.indexedEq
#print axioms PoolDrive.complete
