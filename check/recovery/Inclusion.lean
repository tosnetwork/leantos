import Carry

namespace PairedHistory.Readback.Inclusion

-- One chain of state updates, with block and state labels kept separate.
structure Point where
  height : Nat
  block : String
  state : String
  accounts : Nat
  fees : Nat
  deriving DecidableEq

structure Entry where
  prior : Point
  next : Point
  incoming : Nat
  outgoing : Nat
  fee : Carry.Row
  delivered : List String
  queued : List String
  deriving DecidableEq

def value (p : Point) := p.accounts + p.fees

def follow (p : Point) (e : Entry) : Option Point :=
  if e.prior = p ∧ e.next.height = p.height+1 ∧
      e.fee.prior = p.fees ∧ e.fee.final = e.next.fees ∧
      p.fees + e.fee.collected = e.next.fees + e.fee.recovered ∧
      e.fee.collected = Carry.cost e.fee.ordered + e.fee.inward + e.fee.reward + e.fee.imported ∧
      value p + e.incoming + e.fee.reward + e.fee.imported = value e.next + e.outgoing then
    some e.next
  else none

def walk (s : Point) (xs : List Entry) := xs.foldlM follow s

def inflow (e : Entry) := e.incoming + e.fee.reward + e.fee.imported

theorem flow {s t xs} (ok : walk s xs = some t) :
    t.height = s.height + xs.length ∧
    value s + (xs.map inflow).sum = value t + (xs.map Entry.outgoing).sum := by
  induction xs generalizing s with
  | nil =>
    have eq : s = t := Option.some.inj ok
    simp [eq]
  | cons e es ih =>
    rw [walk,List.foldlM_cons] at ok
    obtain ⟨u,p,q⟩ := Option.bind_eq_some_iff.mp ok
    unfold follow at p
    split at p
    · cases p
      have h := ih q
      simp only [List.length_cons,List.map_cons,List.sum_cons,inflow] at h ⊢
      omega
    contradiction

abbrev Tip := Nat × String
def tip (s : Point) : Tip := (s.height,s.block)
abbrev Main := Entry × Tip

def stamp (height chain : Nat) (e : Entry) : Block :=
  ⟨(height,chain,e.next.height,e.next.state),e.fee.ordered,e.delivered,e.queued⟩

def which (n : Nat) : List Main → Option Nat
  | [] => none
  | (m,d)::ms => if n ≤ d.1 then some m.next.height else which n ms

-- A repeated tip includes no new shard rows. A changed tip must name
-- the last row included now. A completed scan consumes all supplied rows.
def gather (old : Tip) : List Main → List Entry → Option History
  | [], ss => if ss.isEmpty then some [] else none
  | (m,d)::ms, ss => do
    let now := ss.takeWhile fun e => decide (e.next.height ≤ d.1)
    let later := ss.dropWhile fun e => decide (e.next.height ≤ d.1)
    if (now.getLast?.map (fun e => tip e.next)).getD old = d ∧ old.1 ≤ d.1 ∧
        (later.all fun e => decide (d.1 < e.next.height)) then
      let rest ← gather d ms later
      return stamp m.next.height 0 m :: (now.map (stamp m.next.height 1) ++ rest)
    else none

variable {old : Tip} {ms : List Main} {ss : List Entry} {bs : History}

def included (ms : List Main) (e : Entry) :=
  stamp ((which e.next.height ms).getD 0) 1 e

theorem order (ok : gather old ms ss = some bs) :
    bs.filter Carry.master = ms.map (fun x => stamp x.1.next.height 0 x.1) ∧
    (bs.filter (fun b => !Carry.master b)) = ss.map (included ms) ∧
    ∀ e ∈ ss, (which e.next.height ms).isSome := by
  induction ms generalizing old ss bs with
  | nil => cases ss <;> simp [gather] at ok <;> simp [ok]
  | cons x ms ih =>
    obtain ⟨m,d⟩ := x
    rw [gather] at ok
    dsimp only at ok
    split at ok
    · rename_i legal
      obtain ⟨rest,a,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨masters,shards,seen⟩ := ih a
      let p := fun e : Entry => decide (e.next.height ≤ d.1)
      have low : ∀ e ∈ ss.takeWhile p, e.next.height ≤ d.1 :=
        fun e h => of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (p:=p)) e h)
      have high : ∀ e ∈ ss.dropWhile p, d.1 < e.next.height :=
        fun e h => of_decide_eq_true (List.all_eq_true.mp legal.2.2 e h)
      have eq : ss.map (included ((m,d)::ms)) =
          (ss.takeWhile p).map (stamp m.next.height 1) ++ (ss.dropWhile p).map (included ms) := by
        conv => lhs; rw [← List.takeWhile_append_dropWhile (p:=p) (l:=ss),List.map_append]
        congr 1
        · apply List.map_congr_left
          intro e h
          simp [included,which,low e h]
        · apply List.map_congr_left
          intro e h
          simp [included,which,Nat.not_le.mpr (high e h)]
      refine ⟨?_,?_,?_⟩
      · simp only [List.filter_cons,List.filter_append,List.filter_map,masters]
        simp [Function.comp_def,Carry.master,stamp]
      · rw [eq]
        simp only [List.filter_cons,List.filter_append,List.filter_map,shards]
        simp [Function.comp_def,Carry.master,stamp,p]
        exact congrArg _ (List.filter_eq_self.mpr (fun _ _ => rfl))
      · intro e h
        rw [← List.takeWhile_append_dropWhile (p:=p) (l:=ss),List.mem_append] at h
        rcases h with l|r
        · simp [which,low e l]
        · simp [which,Nat.not_le.mpr (high e r),seen e r]
    contradiction

def received (e : Entry) := e.incoming + e.fee.recovered
def spent (e : Entry) := e.outgoing + Carry.cost e.fee.ordered + e.fee.inward

theorem accounts {s t xs} (ok : walk s xs = some t) :
    s.accounts + (xs.map received).sum = t.accounts + (xs.map spent).sum := by
  induction xs generalizing s with
  | nil =>
    have eq : s = t := Option.some.inj ok
    simp [eq]
  | cons e es ih =>
    rw [walk,List.foldlM_cons] at ok
    obtain ⟨u,p,q⟩ := Option.bind_eq_some_iff.mp ok
    unfold follow at p
    split at p
    · rename_i h
      cases p
      have rest := ih q
      simp only [List.map_cons,List.sum_cons,received,spent,value] at h rest ⊢
      omega
    contradiction

def findFee (xs : List Entry) (n : Nat) (state : String) :=
  (xs.find? (fun e => e.next.height == n && e.next.state == state)).map Entry.fee

def table (ms : List Main) (ss : List Entry) : Carry.Table :=
  fun (_,chain,n,state) => findFee (if chain == 0 then ms.map Prod.fst else ss) n state

def initial (a b : Point) : Carry.State := ⟨a.height,b.height,a.fees,b.fees,0⟩

def assemble (a b : Point) (mains : List Main) (shards : List Entry) := do
  let m ← walk a (mains.map Prod.fst)
  let w ← walk b shards
  let book ← gather (tip b) mains shards
  let result ← Carry.run (table mains shards) (initial a b) book
  if result = initial m w then some (book,m,w) else none

variable {a b m w : Point}

theorem checked (ok : assemble a b ms ss = some (bs,m,w)) :
    walk a (ms.map Prod.fst) = some m ∧ walk b ss = some w ∧
    gather (tip b) ms ss = some bs ∧
    Carry.run (table ms ss) (initial a b) bs = some (initial m w) := by
  obtain ⟨u,hu,p⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,hv,p⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨rows,eq,p⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨t,e,p⟩ := Option.bind_eq_some_iff.mp p
  split at p
  · rename_i h
    cases p
    exact ⟨hu,hv,eq,h ▸ e⟩
  contradiction

theorem serviceOrder (ok : assemble a b ms ss = some (bs,m,w)) :
    service Carry.master bs = (ms.map Prod.fst ++ ss).flatMap (fun e => e.fee.ordered) := by
  obtain ⟨h,k,_⟩ := order (checked ok).2.2.1
  simp [service,visit,ledger,h,k,List.flatMap_map,included,stamp]

theorem net (ok : assemble a b ms ss = some (bs,m,w)) :
    let rows := ms.map Prod.fst ++ ss
    a.accounts + b.accounts + (rows.map received).sum =
      m.accounts + w.accounts + (rows.map Entry.outgoing).sum +
      charges bs + (rows.map (fun e => e.fee.inward)).sum := by
  have hm := accounts (checked ok).1
  have hw := accounts (checked ok).2.1
  have eq (xs : List Entry) : (xs.map spent).sum =
      (xs.map Entry.outgoing).sum + Carry.cost (xs.flatMap (fun e => e.fee.ordered)) +
      (xs.map (fun e => e.fee.inward)).sum := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Carry.cost,
        List.map_append,List.sum_append,spent] at ih ⊢
      omega
  have fee : charges bs = Carry.cost ((ms.map Prod.fst ++ ss).flatMap (fun e => e.fee.ordered)) := by
    rw [← serviceOrder ok]
    exact ((regroup Carry.master bs).map Prod.snd).sum_nat.symm
  dsimp only
  rw [fee]
  have r := eq (ms.map Prod.fst ++ ss)
  simp only [List.map_append,List.sum_append] at r ⊢
  omega

theorem resume {x c r ys changes last}
    (ok : assemble a b ms ss = some (bs,m,w)) (root : a.height = 0)
    (start : readPair bs x = some (c,r))
    (read : collect bs x r ys = some (changes,last)) :
    let tab := table ms ss
    ∃ u v, Carry.run tab (initial a b) c = some u ∧
      Carry.run tab u changes = some v ∧ u.pending = 0 ∧ v.pending = 0 ∧
      u.masterFees + Carry.cost (additions Carry.master c last) +
        Carry.total tab Carry.Row.inward changes + Carry.total tab Carry.Row.reward changes =
        v.masterFees + Carry.total tab Carry.Row.recovered changes := by
  obtain ⟨u,v,p,q,_,left,right,eq,_⟩ :=
    Carry.recovered start read root (checked ok).2.2.2 rfl
  exact ⟨u,v,p,q,left,right,eq⟩

namespace Sample
private def left : Point := ⟨0,"ma","m0",12,0⟩
private def right : Point := ⟨0,"sa","s0",5,0⟩
private def x : Point := ⟨1,"mb","m1",10,6⟩
private def y : Point := ⟨1,"sb","s1",3,4⟩
private def leader : Entry := ⟨left,x,0,0,⟨[("t",2)],0,6,6,0,0,0,4⟩,[],[]⟩
private def child : Entry := ⟨right,y,1,2,⟨[("u",1)],0,4,4,0,0,3,0⟩,[],[]⟩
private def keys : List Main := [(leader,tip y)]

#guard assemble left right keys [child] = some ([stamp 1 0 leader, stamp 1 1 child],x,y)
#guard (assemble left right [(leader,(1,"other"))] [child]).isNone
#guard (assemble left right keys []).isNone
#guard (assemble left right [] [child]).isNone
#guard (assemble left right keys [{child with prior := {right with state := "other"}}]).isNone
#guard (assemble left right keys [{child with incoming := 2}]).isNone
#guard (assemble left right keys [{child with outgoing := 1}]).isNone
#guard (assemble left right keys [{child with next := {y with accounts := 4}}]).isNone
#guard (assemble left right keys [{child with prior := {right with block := "other"}}]).isNone
#guard which 1 [(leader,tip right),({child with next := {y with height := 2}},tip y)] == some 2

end Sample
end PairedHistory.Readback.Inclusion
#print axioms PairedHistory.Readback.Inclusion.flow
#print axioms PairedHistory.Readback.Inclusion.order
#print axioms PairedHistory.Readback.Inclusion.accounts
#print axioms PairedHistory.Readback.Inclusion.checked
#print axioms PairedHistory.Readback.Inclusion.serviceOrder
#print axioms PairedHistory.Readback.Inclusion.net
#print axioms PairedHistory.Readback.Inclusion.resume
