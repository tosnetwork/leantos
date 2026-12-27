import BurnSettlement
namespace BurnFlow.Flow.Blackhole.Accounts

open Source (Address)
open Settlement (Receipt amounts incoming)

abbrev Key := Address × Nat
structure Account where
  owner : Address
  times : List Nat
  initial : Coin
  final : Coin

def keys (a : Account) := a.times.map (fun lt => (a.owner,lt))
def events (as : List Account) := as.flatMap keys
def atOwner (id : Address) (xs : List Key) := xs.filter (fun k => k.1 == id)

def ordered (as : List Account) : Bool :=
  decide (as.map Account.owner).Nodup &&
    as.all (fun a => decide (a.times.Pairwise (· < ·)))

def visits (as : List Account) (xs : List Key) : Bool :=
  xs.all (fun k => (as.map Account.owner).contains k.1) &&
    as.all (fun a => atOwner a.owner xs == keys a)

theorem ownerOf {a : Account} {k : Key} (m : k ∈ keys a) : k.1 = a.owner := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem owners {as : List Account} {k : Key} (m : k ∈ events as) :
    k.1 ∈ as.map Account.owner := by
  obtain ⟨a,p,q⟩ := List.mem_flatMap.mp m
  exact List.mem_map.mpr ⟨a,p,(ownerOf q).symm⟩

theorem strictKeys {as : List Account} (good : ordered as = true) : (events as).Nodup := by
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at good
  induction as with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    obtain ⟨⟨fresh,unique⟩,strict⟩ := show
       (a.owner ∉ as.map Account.owner ∧ (as.map Account.owner).Nodup) ∧
       ∀ b ∈ a::as, b.times.Pairwise (· < ·) from by simpa only [List.map_cons,List.nodup_cons] using good
    have tail := ih ⟨unique,fun b m => strict b (by simp [m])⟩
    rw [events,List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_,tail,?_⟩
    · apply List.pairwise_map.mpr
      exact (strict a (by simp)).imp fun h eq => (Nat.ne_of_lt h) (congrArg Prod.snd eq)
    · intro k p j q e
      subst j
      exact fresh ((ownerOf p) ▸ owners q)

theorem projected {as : List Account} (good : (as.map Account.owner).Nodup)
    {a : Account} (m : a ∈ as) : atOwner a.owner (events as) = keys a := by
  induction as with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp good
    change atOwner a.owner (keys b ++ events bs) = _
    unfold atOwner
    rw [List.filter_append]
    rcases List.mem_cons.mp m with eq | member
    · subst b
      have yes : atOwner a.owner (keys a) = keys a :=
        List.filter_eq_self.mpr fun _ h => beq_iff_eq.mpr (ownerOf h)
      have no : atOwner a.owner (events bs) = [] :=
        List.filter_eq_nil_iff.mpr fun _ h e => fresh ((beq_iff_eq.mp e) ▸ owners h)
      change atOwner a.owner (keys a) ++ atOwner a.owner (events bs) = _
      rw [yes,no,List.append_nil]
    · have no : atOwner a.owner (keys b) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k h e
        have eq := (ownerOf h).symm.trans (beq_iff_eq.mp e)
        exact fresh (List.mem_map.mpr ⟨a,member,eq.symm⟩)
      change atOwner a.owner (keys b) ++ atOwner a.owner (events bs) = _
      rw [no,ih distinct member,List.nil_append]

theorem interleaving {as : List Account} {xs : List Key}
    (good : ordered as = true) (ok : visits as xs = true) :
    (events as).Perm xs ∧ xs.Nodup := by
  have unique := strictKeys good
  have distinct : (as.map Account.owner).Nodup := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp good).1
  simp only [visits,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
  have perm : (events as).Perm xs := by
    apply List.perm_iff_count.mpr
    intro k
    by_cases h : k.1 ∈ as.map Account.owner
    · obtain ⟨a,p,e⟩ := List.mem_map.mp h
      have eq : atOwner a.owner (events as) = atOwner a.owner xs :=
        (projected distinct p).trans (ok.2 a p).symm
      have z : (fun j : Key => j.1 == a.owner) k = true := beq_iff_eq.mpr e.symm
      exact (List.count_filter (a:=k) (p:=fun j : Key => j.1 == a.owner) z).symm.trans ((congrArg (List.count k) eq).trans (List.count_filter (a:=k) (p:=fun j : Key => j.1 == a.owner) z))
    · rw [List.count_eq_zero_of_not_mem (fun p => h (owners p)),
          List.count_eq_zero_of_not_mem (fun p => h (ok.1 _ p))]
  exact ⟨perm,perm.nodup unique⟩

variable (v : Nat) (target : Option Address) (book : Key → Receipt)

def ready (a : Account) :=
  Settlement.run v target a.owner a.initial ((keys a).map book) = some a.final

def states (field : Account → Coin) (as : List Account) :=
  (as.map (fun a => (field a).toNat)).sum

def fees (xs : List Key) := amounts Receipt.fee (xs.map book)

theorem accountTotal (as : List Account) :
    fees book (events as) = (as.map (fun a => fees book (keys a))).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp [fees,amounts,events,List.sum_append]

theorem feeOrder {xs ys : List Key} (p : xs.Perm ys) : fees book xs = fees book ys :=
  ((p.map book).map (fun t : Receipt => t.fee.toNat)).sum_nat

theorem balances (as : List Account) (allReady : ∀ a ∈ as, ready v target book a) :
    let tx := (events as).map book
    tx.map Receipt.burned = Source.credits v (some target) (tx.map Receipt.message) ∧
      states Account.initial as + amounts incoming tx =
        states Account.final as + amounts Receipt.exported tx + fees book (events as) +
        total (tx.map Receipt.burned) := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨h,one⟩ := Settlement.path v target a.owner (allReady a (by simp))
    obtain ⟨t,rest⟩ := ih (fun b m => allReady b (by simp [m]))
    constructor
    · change List.map Receipt.burned ((keys a ++ events as).map book) = _
      change _ = Source.credits v (some target) (((keys a ++ events as).map book).map Receipt.message)
      rw [List.map_append,List.map_append,h,t]
      simp [Source.credits]
    · simp only [states,fees,amounts,events,total,List.map_cons,List.sum_cons,
        List.flatMap_cons,List.map_append,List.sum_append] at one rest ⊢
      omega

theorem block (as : List Account) (xs ys : List Key)
    (good : ordered as = true) (buildVisit : visits as xs = true)
    (checkVisit : visits as ys = true) (allReady : ∀ a ∈ as, ready v target book a)
    (n d : BitVec 32) (b f c reward : Coin)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (gross : fees book (events as) + f.toNat + reward.toNat + b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat)
    (room : feeLoss n d (amount (fees book (events as))) b f c +
      total (((events as).map book).map Receipt.burned) < 2^120) :
    let tx := (events as).map book
    let burns := (xs.map book).map Receipt.burned
    let observed := Source.credits v (some target) ((ys.map book).map Receipt.message)
    xs.Nodup ∧ ys.Nodup ∧ fees book xs = fees book ys ∧
    ∃ loss keep,
      builder n d (amount (fees book xs)) b f c reward burns = some (loss,keep) ∧
      validator n d (amount (fees book ys)) b f c reward observed = some (loss,keep) ∧
      loss < 2^120 ∧ keep < 2^120 ∧
      states Account.initial as + amounts incoming tx + f.toNat + reward.toNat + b.toNat =
        states Account.final as + amounts Receipt.exported tx + keep + loss := by
  obtain ⟨p,u⟩ := interleaving good buildVisit
  obtain ⟨q,w⟩ := interleaving good checkVisit
  obtain ⟨origin,bal⟩ := balances v target book as allReady
  have left := (p.map book).map Receipt.burned
  have right : (((events as).map book).map Receipt.burned).Perm
      (Source.credits v (some target) ((ys.map book).map Receipt.message)) := by
    rw [origin]
    exact ((q.map book).map Receipt.message).map _
  have width : (amount (fees book (events as))).toNat = fees book (events as) :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have eq := sumPerm left
  obtain ⟨loss,keep,_,build,validate,l,k,sum⟩ := netCredits n d (amount (fees book (events as)))
    b f c reward pos half small (by rw [width];exact gross) sub _ _ (left.symm.trans right)
    (by rw [←eq];exact room)
  dsimp only
  rw [←feeOrder book p,←feeOrder book q]
  exact ⟨u,w,rfl,_,_,build,validate,l,k,by omega⟩

private def alpha : Account := ⟨1,[4,9],10,9⟩
private def beta : Account := ⟨2,[4,8],5,7⟩

#guard ordered [alpha,beta]
#guard !(ordered [alpha,alpha])
#guard !(ordered [{alpha with times := [4,4]}])
#guard !(ordered [{alpha with times := [9,4]}])
#guard visits [alpha,beta] [(1,4),(2,4),(2,8),(1,9)]
#guard visits [alpha,beta] [(2,4),(1,4),(1,9),(2,8)]
#guard !(visits [alpha,beta] [(1,9),(2,4),(2,8),(1,4)])
#guard !(visits [alpha,beta] [(1,4),(2,4),(2,8)])
#guard !(visits [alpha,beta] [(1,4),(2,4),(2,8),(1,9),(1,9)])
#guard !(visits [alpha,beta] [(1,4),(2,4),(2,8),(1,9),(3,4)])

end BurnFlow.Flow.Blackhole.Accounts
#print axioms BurnFlow.Flow.Blackhole.Accounts.ownerOf
#print axioms BurnFlow.Flow.Blackhole.Accounts.owners
#print axioms BurnFlow.Flow.Blackhole.Accounts.strictKeys
#print axioms BurnFlow.Flow.Blackhole.Accounts.projected
#print axioms BurnFlow.Flow.Blackhole.Accounts.interleaving
#print axioms BurnFlow.Flow.Blackhole.Accounts.accountTotal
#print axioms BurnFlow.Flow.Blackhole.Accounts.feeOrder
#print axioms BurnFlow.Flow.Blackhole.Accounts.balances
#print axioms BurnFlow.Flow.Blackhole.Accounts.block
