import Simplex.Trace
namespace Ballot
open Simplex Simplex.Trace

def parent (c : Cand Nat) : Option (Cand Nat) :=
  if c.slot = 0 then none else some ⟨if c.slot = 3 then 2 else 0,c.hash⟩
def config (n f : Nat) : Setting Nat := ⟨n, fun _ => 1, fun i => decide (n ≤ i.val + f), parent⟩
abbrev Event (n : Nat) := Fin n × Vote Nat
abbrev Log (n : Nat) := List (Event n)
variable {n : Nat}

def tally (l : Log n) (v : Vote Nat) := l.countP fun e => decide (e.2 = v)
def enough (l : Log n) (v : Vote Nat) := decide (n - n/3 ≤ tally l v)

theorem units (p : Fin n → Bool) (ids : List (Fin n)) :
    weighB (fun _ => 1) p ids = (ids.filter p).length := by
  induction ids with
  | nil => rfl
  | cons i ids ih => cases h : p i <;> simp [weighB,h,ih,Nat.add_comm]

theorem uniqueCount (l : Log n) (v : Vote Nat) (nd : l.Nodup) :
    tally l v = ((List.finRange n).filter fun i => decide ((i,v) ∈ l)).length := by
  let ids := (List.finRange n).filter fun i => decide ((i,v) ∈ l)
  have u : ids.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have m : (ids.map fun i => (i,v)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne h => ne (Prod.mk.inj h).1) u
  have p : (l.filter fun e => decide (e.2 = v)).Perm (ids.map fun i => (i,v)) := by
    apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) m).mpr
    rintro ⟨i,w⟩
    simp [ids,List.mem_finRange]
    grind
  rw [tally,List.countP_eq_length_filter,p.length_eq,List.length_map]

theorem countEq (f : Nat) (l : Log n) (v : Vote Nat) (nd : l.Nodup) :
    enough l v = certB (X := config n f) l v := by
  unfold enough certB quorumB
  have full (is : List (Fin n)) : (is.filter fun _ => true) = is := by induction is <;> simp_all
  simp only [config,units,full,List.length_finRange,uniqueCount l v nd]
  rw [show n - n/3 = threshold n by unfold threshold;omega]
  rfl

def kind : Vote Nat → Nat
  | .notarize _ => 0
  | .finalize _ => 1
  | .skip _ => 2
def branch : Vote Nat → Nat
  | .notarize c | .finalize c => c.hash
  | .skip _ => 0

def verdict (a b : Nat) (same : Bool) : Nat :=
  if a = 2 ∨ b = 2 then
    if a = b then 1 else if a = 1 ∨ b = 1 then 2 else 0
  else if !same then 2 else if a = b then 1 else 0

def checkPair (e x : Event n) :=
  if e.2.slot = x.2.slot ∧ e.1 = x.1 then
    verdict (kind e.2) (kind x.2) (branch e.2 == branch x.2)
  else 0

theorem classify (e x : Event n) :
    (checkPair e x = 2 ↔ e.1 = x.1 ∧ conflictB e.2 x.2) ∧
    (checkPair e x = 1 ↔ e = x) := by
  rcases e with ⟨i,a⟩
  rcases x with ⟨j,b⟩
  cases a <;> cases b <;>
    simp [checkPair,verdict,Vote.slot,kind,branch,conflictB] <;>
    grind [Cand]

def free (l : Log n) (x : Event n) := l.all fun e => decide (checkPair e x ≠ 2)
def repeated (l : Log n) (x : Event n) := l.any fun e => decide (checkPair e x = 1)

theorem repeatEq (l : Log n) (x : Event n) : repeated l x = true ↔ x ∈ l := by
  simp [repeated,List.any_eq_true,(classify _ _).2]

theorem freeEq (f : Nat) (l : Log n) (x : Event n) :
    free l x = freeB (X := config n f) l x.1 x.2 := by
  apply List.all_congr rfl
  intro e
  apply Bool.eq_iff_iff.mpr
  simp [ne_eq,(classify e x).1]
  change ¬ e.1 = x.1 ∨ _ ↔ ((e.1 : Fin n) != x.1) = true ∨ _
  simp

def after (s : Nat) := if s = 0 then 0 else if s = 3 then 3 else 1
def ready (l : Log n) (c : Cand Nat) :=
  let p : Cand Nat := ⟨after c.slot - 1, c.hash⟩
  let evidence := enough l (.notarize p) || enough l (.finalize p)
  let through := if c.slot = 2 ∧ !(enough l (.skip 1)) then 1 else c.slot
  (after c.slot == 0 || evidence) && decide (c.slot ≤ through)

theorem readyEq (f : Nat) (l : Log n) (c : Cand Nat) (nd : l.Nodup) (hs : c.slot < 4) :
    ready l c = readyB (X := config n f) l (parent c) c.slot := by
  obtain ⟨s,b⟩ := c
  change s < 4 at hs
  have dis : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases dis with rfl|rfl|rfl|rfl <;>
    simp [ready,readyB,parent,after,countEq f l _ nd,List.range_succ]
  split <;> simp_all

def approve (f : Nat) (l : Log n) (x : Event n) :=
  decide (x.1.val + f ≥ n) || (free l x &&
    match x.2 with
    | .notarize c => ready l c
    | .finalize c => enough l (.notarize c)
    | .skip _ => true)

theorem permission (f : Nat) (l : Log n) (x : Event n) (nd : l.Nodup)
    (hs : x.2.slot < 4) :
    approve f l x = allowed (X := config n f) l x.1 x.2 := by
  unfold approve allowed
  rw [freeEq f]
  obtain ⟨i,v⟩ := x
  cases v with
  | notarize c => simp only [readyEq f l c nd hs];rfl
  | finalize c => simp only [countEq f l _ nd];rfl
  | skip => rfl

def push (f : Nat) (l : Log n) (x : Event n) :=
  if approve f l x && !(repeated l x) then x :: l else l

def good (f : Nat) (l : Log n) :=
  l.Nodup ∧ valid (X := config n f) l = true

theorem preserve (f : Nat) (l : Log n) (x : Event n) (g : good f l)
    (hs : x.2.slot < 4) : good f (push f l x) := by
  unfold push
  split
  · rename_i ok
    rw [Bool.and_eq_true,permission f l x g.1 hs,Bool.not_eq_true'] at ok
    refine ⟨List.nodup_cons.mpr ⟨?_,g.1⟩,?_⟩
    · intro h
      exact Bool.false_ne_true (ok.2.symm.trans ((repeatEq _ _).mpr h))
    · exact Bool.and_eq_true _ _ |>.mpr ⟨g.2,ok.1⟩
  · exact g

theorem repeatNoChange (f : Nat) (l : Log n) (x : Event n) (h : x ∈ l) :
    push f l x = l := by simp [push,(repeatEq _ _).mpr h]

theorem visible (f : Nat) (l : Log n) (x : Event n) :
    tally (push f l x) x.2 =
      tally l x.2 + if approve f l x && !(repeated l x) then 1 else 0 := by
  unfold push tally
  split <;> simp

def run (f : Nat) (l : Log n) (xs : List (Event n)) := xs.foldl (push f) l

theorem closure (f : Nat) (xs : List (Event n)) (l : Log n) (g : good f l)
    (hs : ∀ x ∈ xs, x.2.slot < 4) : good f (run f l xs) := by
  induction xs generalizing l with
  | nil => exact g
  | cons x xs ih =>
    exact ih _ (preserve f l x g (hs x (by simp))) (fun y hy => hs y (by simp [hy]))

theorem reachable (f : Nat) (xs : List (Event n)) (hs : ∀ x ∈ xs, x.2.slot < 4) :
    System.Reachable (Votes.state (X := config n f) (run f [] xs)) :=
  valid_reachable _ (closure f xs [] ⟨by simp,rfl⟩ hs).2

theorem resume (f : Nat) (l : Log n) (a b : List (Event n)) :
    run f l (a ++ b) = run f (run f l a) b := by simp [run]
end Ballot
#print axioms Ballot.units
#print axioms Ballot.uniqueCount
#print axioms Ballot.countEq
#print axioms Ballot.classify
#print axioms Ballot.repeatEq
#print axioms Ballot.freeEq
#print axioms Ballot.readyEq
#print axioms Ballot.permission
#print axioms Ballot.preserve
#print axioms Ballot.repeatNoChange
#print axioms Ballot.visible
#print axioms Ballot.closure
#print axioms Ballot.reachable
#print axioms Ballot.resume

namespace Ballot
open Simplex
variable {n : Nat}

def hit (v w : Vote Nat) :=
  decide (v.slot = w.slot ∧ kind v = kind w ∧ branch v = branch w)

theorem hitEq (v w : Vote Nat) : hit v w = decide (v = w) := by
  apply Bool.eq_iff_iff.mpr
  cases v <;> cases w <;> simp [hit,Vote.slot,kind,branch] <;> grind [Cand]

theorem foldCount (v : Vote Nat) (l : Log n) (acc : Nat) :
    l.foldl (fun a e => if hit e.2 v then a + 1 else a) acc =
      acc + tally l v := by
  induction l generalizing acc with
  | nil => simp [tally]
  | cons e l ih =>
    rw [List.foldl_cons,ih,hitEq]
    by_cases c : e.2 = v <;> simp [tally,c] <;> omega

theorem bounded (v : Vote Nat) (l : Log n) (nd : l.Nodup) : tally l v ≤ n := by
  rw [uniqueCount l v nd]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem parentSlot (s slot : Nat) (h : slot ≠ 0) :
    s + 1 = after slot ↔ s = after slot - 1 := by
  unfold after
  split <;> first | omega | split <;> omega
end Ballot
#print axioms Ballot.hitEq
#print axioms Ballot.foldCount
#print axioms Ballot.bounded
#print axioms Ballot.parentSlot

namespace Ballot
open Simplex Simplex.Trace
abbrev Words := List Nat
abbrev Reply := Bool × List Words
variable {n : Nat}
def legal (x : Event n) := x.2.slot < 4 ∧ branch x.2 < 2
def enc (x : Event n) := [x.1.val,kind x.2,x.2.slot,branch x.2]
def decode (k s b : Nat) : Vote Nat :=
  if k = 0 then .notarize ⟨s,b⟩ else if k = 1 then .finalize ⟨s,b⟩ else .skip s
def emit (f i : Nat) (l : Log n) (x : Event n) : Words :=
  let ok := approve f l x
  let again := repeated l x
  let votes := tally l x.2 + if ok && !again then 1 else 0
  let threshold := decide (n - n/3 ≤ votes)
  [i,ok.toNat,again.toNat,threshold.toNat,(push f l x).length]

def transition (f : Nat) (l : Log n) (x : Event n) :=
  if allowed (X := config n f) l x.1 x.2 && !(l.contains x) then x :: l else l

theorem pushEq (f : Nat) (l : Log n) (x : Event n) (g : good f l) (h : legal x) :
    push f l x = transition f l x := by
  have r : repeated l x = l.contains x := Bool.eq_iff_iff.mpr (by simp [repeatEq])
  rw [push,transition,r,permission f l x g.1 h.1]

def oracle (f i : Nat) (l : Log n) (x : Event n) : Words :=
  let next := transition f l x
  [i,(allowed (X := config n f) l x.1 x.2).toNat,
   (decide (x ∈ l)).toNat,(certB (X := config n f) next x.2).toNat,next.length]

theorem rowEq (f i : Nat) (l : Log n) (x : Event n) (g : good f l) (h : legal x) :
    emit f i l x = oracle f i l x := by
  have rpt : repeated l x = decide (x ∈ l) := Bool.eq_iff_iff.mpr (by simp [repeatEq])
  have e := countEq f (push f l x) x.2 (preserve f l x g h.1).1
  unfold enough at e
  rw [visible] at e
  simp only [emit,oracle,← pushEq f l x g h,← e,← permission f l x g.1 h.1,← rpt]

def loop (f : Nat) : Nat → Nat → Log n → Words → Reply
  | 0, _, _, _ => (true,[])
  | c+1,i,l,who::k::slot::fork::tail =>
    if hv : who < n then
      if k < 3 ∧ slot < 4 ∧ fork < 2 ∧ (k ≠ 2 ∨ fork = 0) then
        let x : Event n := (⟨who,hv⟩,decode k slot fork)
        let res := loop f c (i+1) (push f l x) tail
        (res.1,emit f i l x :: res.2)
      else (false,[])
    else (false,[])
  | _+1,_,_,_ => (false,[])

def drive : Words → Reply
  | n::faulty::count::xs =>
    if 1 ≤ n ∧ n ≤ 4 ∧ faulty ≤ 1 ∧ count < 2^32 then
      loop (n := n) faulty count 0 [] xs
    else (false,[])
  | _ => (false,[])

theorem one (f i c : Nat) (l : Log n) (x : Event n) (h : legal x) (tail : Words) :
    loop f (c+1) i l (enc x ++ tail) =
      let t := loop f c (i+1) (push f l x) tail
      (t.1,emit f i l x :: t.2) := by
  rcases x with ⟨⟨j,hj⟩,v⟩
  cases v <;> simp [legal,branch,Vote.slot] at h <;>
    simp [enc,loop,hj,kind,decode,Vote.slot,branch,h]

def rows (f : Nat) : Nat → Log n → List (Event n) → List Words
  | _,_,[] => []
  | i,l,x::xs => oracle f i l x :: rows f (i+1) (transition f l x) xs

theorem stream (f i c : Nat) (l : Log n) (xs : List (Event n))
    (g : good f l) (ok : ∀ x ∈ xs, legal x) (tail : Words) :
    loop f (c + xs.length) i l (xs.flatMap enc ++ tail) =
      let t := loop f c (i+xs.length) (run f l xs) tail
      (t.1, rows f i l xs ++ t.2) := by
  induction xs generalizing i l with
  | nil => simp [run,rows]
  | cons x xs ih =>
    have h := ok x (by simp)
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,← Nat.add_assoc,
      one f i _ l x h, rowEq f i l x g h,
      ih _ _ (preserve f l x g h.1) (fun y hy => ok y (by simp [hy]))]
    simp [rows,run,← pushEq f l x g h,show i + 1 + xs.length = i + (xs.length+1) by omega]

theorem header (n f c : Nat) (tail : Words) :
    drive (n::f::c::tail) =
      if 1 ≤ n ∧ n ≤ 4 ∧ f ≤ 1 ∧ c < 2^32 then
        loop (n := n) f c 0 [] tail else (false,[]) := by rfl

theorem short (f i c : Nat) (l : Log n) (tail : Words) (h : tail.length < 4) :
    loop f (c+1) i l tail = (false,[]) := by
  match tail with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | _::_::_::_::_ => simp at h;omega

theorem complete (f : Nat) (xs : List (Event n)) (ok : ∀ x ∈ xs, legal x)
    (sizes : 1 ≤ n ∧ n ≤ 4 ∧ f ≤ 1 ∧ xs.length < 2^32) (tail : Words) :
    drive (n::f::xs.length::(xs.flatMap enc ++ tail)) =
      (true,rows f 0 [] xs) ∧
    System.Reachable (Votes.state (X := config n f) (run f [] xs)) := by
  have w := stream f 0 0 [] xs ⟨by simp,rfl⟩ ok tail
  rw [Nat.zero_add] at w
  refine ⟨?_,reachable f xs (fun x hx => (ok x hx).1)⟩
  rw [header,ite_eq_left sizes,w]
  simp [loop]

theorem reject (f i c : Nat) (l : Log n) (who k s b : Nat) (tail : Words)
    (bad : ¬(who < n ∧ k < 3 ∧ s < 4 ∧ b < 2 ∧ (k ≠ 2 ∨ b = 0))) :
    loop f (c+1) i l (who::k::s::b::tail) = (false,[]) := by
  rw [loop]
  split
  · split <;> first | rfl | omega
  · rfl

theorem stop (f c : Nat) (xs : List (Event n)) (ok : ∀ x ∈ xs, legal x)
    (sizes : 1 ≤ n ∧ n ≤ 4 ∧ f ≤ 1 ∧ c + xs.length < 2^32)
    (tail : Words) (failed : loop f c xs.length (run f [] xs) tail = (false,[])) :
    drive (n::f::(c+xs.length)::(xs.flatMap enc ++ tail)) =
      (false,rows f 0 [] xs) := by
  rw [header,ite_eq_left sizes,stream f 0 c [] xs ⟨by simp,rfl⟩ ok tail,Nat.zero_add,failed]
  simp
theorem runEq (f : Nat) (l : Log n) (xs : List (Event n))
    (g : good f l) (ok : ∀ x ∈ xs, legal x) :
    run f l xs = xs.foldl (transition f) l := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    have h := ok x (by simp)
    rw [List.foldl_cons,← pushEq f l x g h]
    exact ih _ (preserve f l x g h.1) (fun y hy => ok y (by simp [hy]))
end Ballot
#print axioms Ballot.pushEq
#print axioms Ballot.runEq
#print axioms Ballot.rowEq
#print axioms Ballot.one
#print axioms Ballot.stream
#print axioms Ballot.header
#print axioms Ballot.short
#print axioms Ballot.complete
#print axioms Ballot.reject
#print axioms Ballot.stop

namespace Ballot
open Simplex Simplex.Trace

theorem unpack {n : Nat} (who k s b : Nat) (hw : who < n)
    (fields : k < 3 ∧ s < 4 ∧ b < 2 ∧ (k ≠ 2 ∨ b = 0)) :
    let x : Event n := (⟨who,hw⟩,decode k s b)
    legal x ∧ enc x = [who,k,s,b] := by
  have splitKind : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases splitKind with rfl|rfl|rfl <;> simp_all [decode,legal,enc,kind,branch,Vote.slot]

theorem prefixInputs {n : Nat} (f c i : Nat) (l : Log n) (words : Words)
    (ok : (loop f c i l words).1 = true) :
    ∃ (xs : List (Event n)) (tail : Words),
      xs.length = c ∧ (∀ x ∈ xs, legal x) ∧ words = xs.flatMap enc ++ tail := by
  induction c generalizing words i l with
  | zero => exact ⟨[],words,rfl,by simp,rfl⟩
  | succ c ih =>
    match words with
    | [] | [_] | [_,_] | [_,_,_] => simp [loop] at ok
    | w::k::s::b::rest =>
      rw [loop] at ok
      split at ok
      · rename_i hw
        split at ok
        · rename_i fields
          let x : Event n := (⟨w,hw⟩,decode k s b)
          obtain ⟨xs,tail,len,valid,eq⟩ := ih (i+1) (push f l x) rest ok
          have u : legal x ∧ enc x = [w,k,s,b] := unpack w k s b hw fields
          refine ⟨x::xs,tail,by simp [len],?_,?_⟩
          · simpa using And.intro u.1 valid
          · simp [u.2,eq]
        · contradiction
      · contradiction

theorem exact (n f count : Nat) (words : Words) (output : List Words) :
    drive (n::f::count::words) = (true,output) ↔
      1 ≤ n ∧ n ≤ 4 ∧ f ≤ 1 ∧ count < 2^32 ∧
      ∃ (xs : List (Event n)) (tail : Words), xs.length = count ∧
        (∀ x ∈ xs, legal x) ∧ words = xs.flatMap enc ++ tail ∧ output = rows f 0 [] xs := by
  constructor
  · intro h
    have result := h
    rw [header] at h
    split at h
    · rename_i p
      obtain ⟨xs,tail,rfl,valid,rfl⟩ := prefixInputs f count 0 ([] : Log n) words (congrArg Prod.fst h)
      rw [(complete f xs valid p tail).1] at result
      exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,xs,tail,rfl,valid,rfl,(Prod.mk.inj result).2.symm⟩
    · simp at h
  · rintro ⟨a,b,c,d,xs,tail,rfl,ok,rfl,rfl⟩
    exact (complete f xs ok ⟨a,b,c,d⟩ tail).1

#guard drive [1,0,2,0,0,0,0,0,0,0,0] == (true,[[0,1,0,1,1],[1,1,1,1,1]])
#guard drive [1,0,2,0,0,0,0,0,2,0,1] == (false,[[0,1,0,1,1]])
#guard drive [4,1,0,91] == (true,[])
#guard drive [1,0,1,0,0,0] == (false,[])

end Ballot
#print axioms Ballot.unpack
#print axioms Ballot.prefixInputs
#print axioms Ballot.exact
