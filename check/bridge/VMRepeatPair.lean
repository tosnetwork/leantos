namespace VMMap
open Machine

theorem repeatRoute (mode inner : Nat) (brk : Bool) :
    common_repeatRoute mode inner brk = RepeatPair.route mode inner brk := by
  unfold common_repeatRoute RepeatPair.route
  grind

theorem repeatDelta (mode inner : Nat) :
    common_repeatDelta mode inner = RepeatPair.delta mode inner := by
  unfold common_repeatDelta RepeatPair.delta
  grind

theorem repeatVisits (r n : Nat) :
    common_repeatVisits r n = RepeatPair.visits r n := by
  unfold common_repeatVisits RepeatPair.visits
  grind

theorem repeatStatus (r : Nat) (outer : Bool) :
    common_repeatStatus r outer = RepeatPair.status r outer := by
  unfold common_repeatStatus RepeatPair.status
  grind

end VMMap

#print axioms VMMap.repeatRoute
#print axioms VMMap.repeatDelta
#print axioms VMMap.repeatVisits
#print axioms VMMap.repeatStatus
