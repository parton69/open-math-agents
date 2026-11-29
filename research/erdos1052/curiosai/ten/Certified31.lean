import Split

/-! Finite prefix verification. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 250000
set_option maxHeartbeats 0

theorem part9_3_5_7_31_37_61 : reject 256 4 62 78995 77824 [3,5,7,31,37,61] [61,37,19,31,7,5,3,2] = true := by
  decide +kernel

theorem part9_3_5_7_31_37_73 : reject 256 4 74 79205 77824 [3,5,7,31,37,73] [73,37,19,31,7,5,3,2] = true := by
  decide +kernel

theorem part9_3_5_7_31_43_61 : reject 256 4 62 91805 90112 [3,5,7,31,43,61] [61,43,11,31,7,5,3,2] = true := by
  decide +kernel

theorem part9_3_5_7_31_37 : reject 256 5 38 40145 38912 [3,5,7,31,37] [37,19,31,7,5,3,2] = true := by
  apply reject_of_selected (skip := [61,73])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_37_61
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_37_73

theorem part9_3_5_7_31_43 : reject 256 5 44 46655 45056 [3,5,7,31,43] [43,11,31,7,5,3,2] = true := by
  apply reject_of_selected (skip := [61])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_5_7_31_43_61

theorem part9_3_5_7_31 : reject 256 6 32 1085 1024 [3,5,7,31] [31,7,5,3,2] = true := by
  apply reject_of_selected (skip := [37,43])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_37
    · exact childReject_of_state (by decide +kernel) part9_3_5_7_31_43

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.part9_3_5_7_31
