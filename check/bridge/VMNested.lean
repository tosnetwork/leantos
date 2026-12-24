namespace VMMap
open Machine

theorem nestedWidth (level : Nat) : common_nestedWidth level = Nested.width level := by
  unfold common_nestedWidth Nested.width
  grind

theorem nestedDispatch (code handler : Nat) :
    common_nestedDispatch code handler = Nested.dispatch code handler := by
  unfold common_nestedDispatch Nested.dispatch
  grind

theorem nestedExit (code handler tail : Nat) :
    common_nestedExit code handler tail = Nested.result code handler tail := by
  unfold common_nestedExit Nested.result
  grind

theorem nestedFinish (code : Nat) : common_nestedFinish code = Nested.finish code := by
  unfold common_nestedFinish Nested.finish
  grind

end VMMap

#print axioms VMMap.nestedWidth
#print axioms VMMap.nestedDispatch
#print axioms VMMap.nestedExit
#print axioms VMMap.nestedFinish
