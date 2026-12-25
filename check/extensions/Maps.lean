-- The harness prepends the nine terms rendered directly from relay/specs.
namespace RelayMap

theorem arity : ∀ i : Fin 14, common_arity (i.val/2) = arities[i.val]! := by decide +kernel
theorem width : ∀ i : Fin 14, common_width (i.val/2) = widths[i.val]! := by decide +kernel

theorem immediate (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Bridge.pack x y + 17 = common_packed x y := by
  unfold Bridge.pack common_packed
  omega

theorem price (t : Bridge.Table) (w : Nat) :
    Bridge.rate t w = common_price w (if Bridge.warm t w then 1 else 0) := by
  cases h : Bridge.warm t w <;> simp [Bridge.rate,common_price,h]

theorem phase (g : Nat) (a b : List Nat) :
    let s := Bridge.phase g (0+2) (0,0) (common_charge 0::a)
    let t := Bridge.phase g (1+2) s [common_charge 1]
    let u := Bridge.phase g (2+2) t (common_charge 2::b)
    Bridge.phase g (3+2) u [common_charge 3] = Bridge.four g a b := by rfl

theorem advance (g u m c k : Nat) :
    Bridge.advance g k (u,m) c = (common_advance g u c,common_marker g u m k) := by
  unfold Bridge.advance common_advance common_marker
  split <;> simp_all

theorem finish (g u m : Nat) :
    Bridge.finish g (u,m) = (common_status g u,u,common_steps g u m) := by
  unfold Bridge.finish common_status common_steps
  split <;> simp_all

end RelayMap
#print axioms RelayMap.arity
#print axioms RelayMap.width
#print axioms RelayMap.immediate
#print axioms RelayMap.price
#print axioms RelayMap.phase
#print axioms RelayMap.advance
#print axioms RelayMap.finish
