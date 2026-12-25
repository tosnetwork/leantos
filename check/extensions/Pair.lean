import Blocks
namespace Pair
open Machine.Page (charge)
open Machine.VMExtensions (price admissible tag run)

-- In the finite plan, negative tokens stand for cells, nonnegative ones for fixed fees.
abbrev Plan := List Int

def hit (seen : Plan) (v : Int) := decide (v < 0 ∧ v ∈ seen)
def fee (seen : Plan) (v : Int) := if v < 0 then if hit seen v then 25 else 100 else v.toNat
def charges (seen p : Plan) := p.map (fee seen)
def hits (seen p : Plan) := (p.filter (hit seen)).length

theorem rebate (seen p : Plan) :
    (charges seen p).sum + 75 * hits seen p = (charges [] p).sum := by
  induction p with
  | nil => simp [charges,hits]
  | cons v p ih =>
    simp only [charges,hits,List.filter_cons,List.map_cons,List.sum_cons] at *
    by_cases neg : v < 0
    · by_cases e : v ∈ seen <;> simp [fee,hit,neg,e] at * <;> omega
    · simp [fee,hit,neg] at *;omega

theorem covered (g u : Nat) (xs : List Nat) :
    charge g u xs ≤ g ↔ u + xs.sum ≤ g := by
  induction xs generalizing u with
  | nil => simp [charge]
  | cons c cs ih =>
    rw [charge,List.sum_cons]
    split
    · omega
    rw [ih];omega

theorem paid (g u : Nat) (xs : List Nat) (enough : u + xs.sum ≤ g) :
    charge g u xs = u + xs.sum := by
  induction xs generalizing u with
  | nil => simp [charge]
  | cons c cs ih =>
    rw [List.sum_cons] at enough
    rw [charge,List.sum_cons,ite_eq_right (by omega),ih _ (by omega)];omega

theorem firstShort (g u c : Nat) (xs ys : List Nat)
    (enough : u + xs.sum ≤ g) (low : g < u + xs.sum + c) :
    charge g u (xs ++ c::ys) = u + xs.sum + c := by
  induction xs generalizing u with
  | nil => simp only [List.sum_nil,Nat.add_zero] at low; simp [charge,low]
  | cons x xs ih =>
    rw [List.sum_cons] at enough low
    rw [List.cons_append,charge,ite_eq_right (by omega),ih _ (by omega) (by omega),List.sum_cons]
    omega

theorem collapse (g u : Nat) (xs ys : List Nat) (enough : u + xs.sum ≤ g) :
    charge g u (xs ++ ys) = charge g (u+xs.sum) ys := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons] at enough
    rw [List.cons_append,charge,ite_eq_right (by omega),ih _ (by omega),List.sum_cons,Nat.add_assoc]

-- The projected output of a complete public fixture is a label and an arity.
def cold (k t g : Nat) (p : Plan) :=
  let u := charge g 0 (34 :: charges [] p ++ [5])
  if g < u then (14,u,[u]) else (0,u,[tag k t,if k = 4 then 8 else 1])

theorem projection (k t g : Nat) (p : Plan) (valid : t < 2)
    (identity : (charges [] p).sum = price k t) (domain : admissible k t g) :
    cold k t g p = run k t g := by
  have z : t ≠ 2 := by omega
  simp only [admissible,Bool.or_eq_true,decide_eq_true_eq] at domain
  rcases domain with h|h
  · simp [cold,run,charge,h]
  have ext := collapse g 0 (34 :: charges [] p) [5] (by simpa [identity])
  rw [List.sum_cons,Nat.zero_add,identity] at ext
  unfold cold run
  rw [ext]
  simp [charge,show ¬g < 34 by omega,show ¬g < 34 + price k t by omega,z]

def series (a b : Plan) := [34] ++ charges [] a ++ [26,34] ++ charges a b ++ [5]
def cost (a b : Plan) := (series a b).sum

theorem exactPrice (a b : Plan) :
    cost a b + 75 * hits a b = 99 + (charges [] a).sum + (charges [] b).sum := by
  have h := rebate a b
  simp [cost,series];omega

theorem symmetry (a b : Plan) (agree : hits a b = hits b a) :
    cost a b = cost b a := by
  have h := exactPrice a b
  have r := exactPrice b a
  omega

def result (a b : Plan) (g : Nat) :=
  let u := charge g 0 (series a b)
  let first := 34 + (charges [] a).sum
  let swap := first + 26
  if g < u then (14,u,if g < first then 2 else if g < swap then 3 else if g < cost a b - 5 then 4 else 5)
  else (0,u,4)

theorem success (a b : Plan) (g : Nat) :
    result a b g = (0,cost a b,4) ↔ cost a b ≤ g := by
  have h := covered g 0 (series a b)
  simp only [Nat.zero_add] at h
  by_cases e : cost a b ≤ g
  · have eq := paid g 0 (series a b) (by simpa [cost] using e)
    simp [result,eq,cost,show ¬ g < (series a b).sum by exact Nat.not_lt.mpr e]
    exact e
  · have low := Nat.lt_of_not_ge (mt h.mp e)
    simp [result,low,e]

theorem saving (a b : Plan) (g : Nat) :
    result a b g = (0,cost a b,4) ↔
    99 + (charges [] a).sum + (charges [] b).sum ≤ g + 75 * hits a b := by
  rw [success,← exactPrice];omega

theorem lastUnit (a b : Plan) :
    result a b (cost a b - 1) = (14,cost a b,5) := by
  let xs := [34] ++ charges [] a ++ [26,34] ++ charges a b
  have e : cost a b = xs.sum + 5 := by simp [cost,series,xs];omega
  have p : 34 + (charges [] a).sum + 26 ≤ xs.sum := by simp [xs];omega
  have h := firstShort (cost a b-1) 0 5 xs [] (by omega) (by omega)
  unfold result
  change charge (cost a b-1) 0 (series a b) = _ at h
  simp only [h]
  repeat' first | split | omega | (simp <;> omega)

-- Lists in these theorems start at the top of the stack.
def relay {α : Type} (a b suffix : List α) :=
  Blocks.rotv b.length a.length (a ++ (b ++ suffix))

theorem handoff {α : Type} (a b suffix : List α) :
    relay a b suffix = b ++ (a ++ suffix) := by
  rw [relay,Blocks.rotatePieces,List.append_assoc]

theorem preserved {α : Type} (a b c suffix : List α) :
    (relay a b suffix).take b.length = b ∧
    c ++ (relay a b suffix).drop b.length = c ++ (a ++ suffix) := by
  rw [handoff,List.take_left,List.drop_left];exact ⟨rfl,rfl⟩

theorem immediate (a b : Nat) (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 16) :
    let arg := (b-1)*16 + a-1
    arg < 256 ∧ Blocks.hi arg + 1 = b ∧ Blocks.lo arg + 1 = a := by
  dsimp only
  rw [(Blocks.fields _).1,(Blocks.fields _).2];omega


-- The concrete tariff inserts each visited token as the instruction executes.
def walk (seen : Plan) : Plan → List Nat
  | [] => []
  | x::xs => fee seen x :: walk (x::seen) xs

def clean (p : Plan) := (p.filter (· < 0)).Nodup

theorem fresh (p seen : Plan) (h : clean p) : walk seen p = charges seen p := by
  induction p generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have tail : clean xs := by
      unfold clean at *
      by_cases e : x < 0 <;> simp [e] at *
      exact h.2
      exact h
    rw [walk,ih _ tail]
    unfold charges
    rw [List.map_cons]
    congr 1
    apply List.map_congr_left
    intro z hz
    by_cases e : z < 0
    · have nz : z ≠ x := by
        intro eq;subst x
        simp [clean,e] at h
        exact h.1 (by simp [hz])
      simp [fee,hit,nz]
    · simp [fee,e]

theorem join (a b seen : Plan) :
    walk seen (a ++ b) = walk seen a ++ walk (a.reverse ++ seen) b := by
  induction a generalizing seen with
  | nil => simp [walk]
  | cons x xs ih => simp [walk,ih]

theorem cache (a b : Plan) (ha : clean a) (hb : clean b) :
    walk [] (a ++ b) = charges [] a ++ charges a b := by
  rw [join,fresh _ _ ha,fresh _ _ hb,List.append_nil]
  congr 1
  unfold charges
  apply List.map_congr_left
  intro x _
  simp [fee,hit]

theorem order (a b : Plan) (ha : clean a) (hb : clean b) :
    hits a b = hits b a := by
  unfold hits
  have sub (p q : Plan) : p.filter (hit q) = (p.filter (· < 0)).filter (· ∈ q) := by
    rw [List.filter_filter]; apply List.filter_congr; intro x _; simp [hit, Bool.and_comm]
  rw [sub,sub]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist hb) (List.Nodup.sublist List.filter_sublist ha)).mpr
  intro x
  simp; grind

theorem sameCost (a b : Plan) (ha : clean a) (hb : clean b) :
    cost a b = cost b a := symmetry a b (order a b ha hb)

end Pair
