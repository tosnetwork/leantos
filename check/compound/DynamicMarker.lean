import DynamicRoute
namespace DynamicRoute
open Machine.Dynamic

theorem dataNext (n : Nat) : data (n+1) = .num 0 :: (data (n+1)).drop 1 := by
  simp [data,List.range_succ_eq_map]

theorem dataPair (n : Nat) :
    data (n+2) = .num 0 :: .num 1 :: (data (n+2)).drop 2 := by
  simp [data,List.range_succ_eq_map]

theorem lostUnary (op n x y : Nat) (u : arity op = 1) :
    args op (n+1) x y 1 = ⟨(data (n+1)).drop 1,0,0,0⟩ := by
  have a : op ≠ 104 := by intro e;subst op;contradiction
  have p : ¬(op = 99 ∨ op = 100) := by intro e;simp [arity,a,e] at u
  simp [args,bottom,read,a,p]
  conv => lhs; rw [dataNext]
  simp [index]

theorem lostBoth (op n x y : Nat) (p : op = 99 ∨ op = 100) :
    args op (n+2) x y 1 = ⟨(data (n+2)).drop 2,1,0,0⟩ := by
  have a : op ≠ 104 := by omega
  simp [args,bottom,read,a,p]
  conv => lhs; rw [dataPair]
  simp [index]

theorem lostTop (op n x y m : Nat) (p : op = 99 ∨ op = 100) (z : 1 < m) :
    args op (n+1) x y m = ⟨(data (n+1)).drop 1,0,index (argument x),0⟩ := by
  have a : op ≠ 104 := by omega
  simp [args,bottom,read,a,p,show m ≠ 1 by omega,show m ≠ 0 by omega]
  conv => lhs; rw [dataNext]
  simp [index]

theorem extraMarker (op n x y m : Nat) (u : arity op = 1) (z : 1 < m) :
    args op n x y m = ⟨data n,index (argument x),0,0⟩ := by
  have a : op ≠ 104 := by intro e;subst op;contradiction
  have p : ¬(op = 99 ∨ op = 100) := by intro e;simp [arity,a,e] at u
  simp [args,bottom,read,a,p,show m ≠ 1 by omega,show m ≠ 0 by omega]

theorem incompatible (op n x y m : Nat) (bad : ¬compatible op n m) :
    (args op n x y m).missing = 0 ∧ (args op n x y m).xs.length ≤ n := by
  have a : op ≠ 104 := by intro e;exact bad (.inl e)
  by_cases p : op = 99 ∨ op = 100
  · by_cases z : m = 1
    · have d : 2 ≤ n := by simp [compatible,a,p,z] at bad;omega
      rw [show n = n-2+2 by omega,z,lostBoth _ _ _ _ p]
      simp [data]
    · have d : 0 < n ∧ 1 < m := by simp [compatible,a,p,z] at bad;omega
      rw [show n = n-1+1 by omega,lostTop _ _ _ _ _ p d.2]
      simp [data]
  · have u : arity op = 1 := by simp [arity,a,p]
    by_cases z : m = 1
    · have d : 0 < n := by simp [compatible,a,p,z] at bad;omega
      rw [show n = n-1+1 by omega,z,lostUnary _ _ _ _ u]
      simp [data]
    · have h : 1 < m := by simp [compatible,a,p,z] at bad;omega
      rw [extraMarker _ _ _ _ _ u h]
      simp [data]

theorem free (op n x y m : Nat) (d : n ≤ 255) :
    extra op (args op n x y m) = 0 := by
  by_cases h : compatible op n m
  · exact bounded _ _ _ _ _ h d
  · have size := Nat.le_trans (incompatible op n x y m h).2 d
    generalize args op n x y m = a at size ⊢
    unfold extra
    split
    · rfl
    next ok =>
      have k := enough op a.xs.length a.x a.y a.missing (show err op a = 0 from by exact Decidable.byContradiction ok)
      unfold need at k
      repeat' first | omega | split at k | split

-- A successful read leaves precisely the suffix of the original data,
-- so restoring a position only requires its offset into that suffix.
theorem suffix (o n x y m g : Nat) (ok : (observed o n x y m g).1 = 0) :
    (args o n x y m).xs = (data n).drop (n - (args o n x y m).xs.length) := by
  by_cases h : compatible o n m
  · rw [tags _ _ _ _ _ _ h ok]
    simp [data]
  have a : o ≠ 104 := by intro e; exact h (.inl e)
  by_cases p : o = 99 ∨ o = 100
  · by_cases z : m = 1
    · have d : 2 ≤ n := by simp [compatible,a,p,z] at h; omega
      rw [show n = n-2+2 by omega,z,lostBoth _ _ _ _ p]
      simp [data]
    · have d : 0 < n ∧ 1 < m := by simp [compatible,a,p,z] at h; omega
      rw [show n = n-1+1 by omega,lostTop _ _ _ _ _ p d.2]
      simp [data]
  · have u : arity o = 1 := by simp [arity,a,p]
    by_cases z : m = 1
    · have d : 0 < n := by simp [compatible,a,p,z] at h; omega
      rw [show n = n-1+1 by omega,z,lostUnary _ _ _ _ u]
      simp [data]
    · have t : 1 < m := by simp [compatible,a,p,z] at h; omega
      rw [extraMarker _ _ _ _ _ u t]
      simp [data]

theorem restoredSlot (o n x y m g j : Nat) (ok : (observed o n x y m g).1 = 0)
    (pos : j ∈ (observed o n x y m g).2.2) :
    lookup (args o n x y m).xs j = .num (↑(n - (args o n x y m).xs.length + j : Nat)) := by
  by_cases h : compatible o n m
  · rw [model _ _ _ _ _ _ h] at pos
    have good := ok
    rw [model _ _ _ _ _ _ h] at good
    rw [succeeded _ _ _ _ _ _ good] at pos
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pos
    rw [payload _ _ _ _ _ _ _ h ok (List.mem_range.mp hi),tags _ _ _ _ _ _ h ok]
    simp [data]
  have d := (incompatible o n x y m h).2
  have eq := suffix _ _ _ _ _ _ ok
  have a : o ≠ 104 := by intro e;exact h (.inl e)
  unfold observed at pos ok
  dsimp only at pos ok
  rw [succeeded _ _ _ _ _ _ ok] at pos
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pos
  have b := (within o _ _ _ i (enough _ _ _ _ _ ((Machine.Dynamic.success _ _ _ _ _ _).mp ok).1)
    (List.mem_range.mp hi)).resolve_right (fun r => a r.1)
  generalize slot o _ _ _ i = v at b ⊢
  have bound : n - (args o n x y m).xs.length + v < n := by omega
  unfold lookup
  conv => lhs; rw [eq]
  simp [data,List.getElem?_drop,List.getElem?_range bound]

theorem recovery (o n x y m g : Nat) (ok : (observed o n x y m g).1 = 0) :
    restored o n x y m g =
      (0,23,(observed o n x y m g).2.2.map (fun j => n - (args o n x y m).xs.length + j)) := by
  have cost : (observed o n x y m g).2.1 = 23 := by
    unfold observed at ok ⊢
    dsimp only at ok ⊢
    rw [succeeded _ _ _ _ _ _ ok]
  simp only [restored,ok,cost,ite_true]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [Int.toNat_natCast,restoredSlot _ _ _ _ _ _ _ ok hj]

def agrees (o n x y m g : Nat) : Prop :=
  compatible o n m ∨ g < 18 ∨
    (err o (args o n x y m) ≠ 0 ∧ (g < 68 ∨ err o (args o n x y m) = 2))

theorem agreesExact (o n x y m g : Nat) (s : supported o) (h : agrees o n x y m g) :
    DynamicCommand.receipt o n x y m g = restored o n x y m g := by
  rw [DynamicCommand.receiptExact _ _ _ _ _ _ s]
  by_cases c : compatible o n m
  · rw [full _ _ _ _ _ _ c,model _ _ _ _ _ _ c]
  have a : o ≠ 104 := by intro e; exact c (.inl e)
  have b : m ≠ 0 := by intro e; exact c (.inr (.inl e))
  have miss : fault o n x y m = 2 := by simp [fault,a,b]
  unfold agrees err at h
  rcases h with bad|low|⟨nonzero,low|two⟩
  · contradiction
  · simp [restored,observed,run,low]
  · by_cases l : g < 18 <;> simp [restored,observed,run,miss,nonzero,low,l]
  · by_cases l : g < 18 <;> by_cases t : g < 68 <;> simp [restored,observed,run,miss,two,l,t]

theorem packetIff (k o n x y m g : Nat) (s : supported o) :
    Compound.wire k (DynamicCommand.receipt o n x y m g) =
      Compound.wire k (restored o n x y m g) ↔ agrees o n x y m g := by
  refine ⟨fun eq => ?_,fun h => congrArg (Compound.wire k) (agreesExact _ _ _ _ _ _ s h)⟩
  by_cases c : compatible o n m
  · exact .inl c
  by_cases l : g < 18
  · exact .inr (.inl l)
  have a : o ≠ 104 := by intro e; exact c (.inl e)
  have b : m ≠ 0 := by intro e; exact c (.inr (.inl e))
  have miss : fault o n x y m = 2 := by simp [fault,a,b]
  rw [DynamicCommand.receiptExact _ _ _ _ _ _ s] at eq
  have head := (List.cons.inj eq).1
  refine .inr (.inr ?_)
  unfold err
  by_cases f : fault o (args o n x y m).xs.length (args o n x y m).x
      (args o n x y m).y (args o n x y m).missing = 0
  · by_cases t : g < 68 <;> by_cases u : g < 23 <;>
      simp [restored,observed,run,miss,l,f,t,u] at head <;> omega
  · refine ⟨f,?_⟩
    by_cases t : g < 68
    · exact .inl t
    · right
      simp [restored,observed,run,miss,l,f,t] at head
      omega

theorem receiptIff (o n x y m g : Nat) (s : supported o) :
    DynamicCommand.receipt o n x y m g = restored o n x y m g ↔ agrees o n x y m g :=
  ⟨fun e => (packetIff 0 _ _ _ _ _ _ s).mp (congrArg (Compound.wire 0) e),
    agreesExact _ _ _ _ _ _ s⟩

theorem streamIff (k i n x y m g : Nat) (lo : 864 ≤ i) (hi : i ≤ 875) (notTuck : i ≠ 870)
    (depth : n ≤ 255)
    (hx : x < 2^32) (hy : y < 2^32) (hm : m < 2^32) (hg : g < 2^32)
    (fit : k*1000+256 < 2^64) (xs : List Nat) :
    DynamicCommand.stream true (k::i::n::x::y::m::g::xs) =
      ((DynamicCommand.stream false xs).1,
       Compound.wire k (restored (i%256) n x y m g) ++ (DynamicCommand.stream false xs).2) ↔
       agrees (i%256) n x y m g := by
  have ok := ((selector i).mpr ⟨lo,hi,notTuck⟩).2.2
  have eq : i%256 = i-768 := by omega
  have hi' : i-768+768 = i := by omega
  have step := DynamicCommand.retained k _ n x y m g ok depth hx hy hm hg fit xs
  rw [hi'] at step
  rw [step,eq,←DynamicCommand.receiptExact _ _ _ _ _ _ ok]
  simpa using packetIff k _ n x y m g ok

private def sample (op n x m : Nat) :=
  let a := args op n x 0 m
  (a.xs.length,a.x,a.y,a.missing)
#guard sample 96 2 42 1 == (1,0,0,0)
#guard sample 96 0 42 1 == (0,0,0,1)
#guard sample 96 0 42 2 == (0,42,0,0)
#guard sample 99 1 42 1 == (0,0,0,1)
#guard sample 99 2 42 1 == (0,1,0,0)
#guard sample 100 3 42 2 == (2,0,42,0)
#guard sample 100 0 42 2 == (0,0,0,1)
#guard sample 104 3 42 2 == (3,0,0,0)
#guard restored 96 2 42 7 1 23 == (0,23,[1,1])
#guard restored 99 4 42 7 1 23 == (0,23,[2,3])
#guard restored 96 255 42 7 1 23 == (0,23,1::(List.range 255).drop 1)
#guard restored 96 2 42 7 1 18 == (14,23,[23])
#guard DynamicCommand.receipt 96 2 42 7 1 18 == (14,68,[68])
end DynamicRoute
