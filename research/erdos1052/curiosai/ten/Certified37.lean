import Split

/-! Finite prefix verification. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 250000
set_option maxHeartbeats 0

theorem part9_3_7_11_13_19_25_79 : reject 256 3 80 16511 16384 [3,7,11,13,19,5,79] [79,19,5,13,11,7,3,2] = true := by
  decide +kernel

theorem part9_3_7_11_13_19_31_37 : reject 256 3 38 164021 163840 [3,7,11,13,19,31,37] [37,31,19,5,13,11,7,3,2] = true := by
  decide +kernel

theorem part9_3_7_11_13_19_25 : reject 256 4 26 1045 1024 [3,7,11,13,19,5] [19,5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [79])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_25_79

theorem part9_3_7_11_13_19_31 : reject 256 4 32 84227 81920 [3,7,11,13,19,31] [31,19,5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [37])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_31_37

theorem part9_3_7_11_13_25_31 : reject 256 4 32 8525 8192 [3,7,11,13,5,31] [31,5,13,11,7,3,2] = true := by
  decide +kernel

theorem part9_3_7_11_13_19 : reject 256 5 20 2717 2560 [3,7,11,13,19] [19,5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [25,31])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_25
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19_31

theorem part9_3_7_11_13_25 : reject 256 5 26 275 256 [3,7,11,13,5] [5,13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [31])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13_25_31

theorem part9_3_7_11_13 : reject 256 6 14 143 128 [3,7,11,13] [13,11,7,3,2] = true := by
  apply reject_of_selected (skip := [19,25])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_19
    · exact childReject_of_state (by decide +kernel) part9_3_7_11_13_25

theorem part9_3_7_13_19 : reject 256 6 20 741 640 [3,7,13,19] [19,5,13,7,3,2] = true := by
  decide +kernel

theorem part9_3_7_11 : reject 256 7 12 77 64 [3,7,11] [11,7,3,2] = true := by
  apply reject_of_selected (skip := [13])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_11_13

theorem part9_3_7_13 : reject 256 7 14 39 32 [3,7,13] [13,7,3,2] = true := by
  apply reject_of_selected (skip := [19])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact childReject_of_state (by decide +kernel) part9_3_7_13_19

theorem part9_3_7 : reject 256 8 8 21 16 [3,7] [7,3,2] = true := by
  apply reject_of_selected (skip := [11,13])
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact childReject_of_state (by decide +kernel) part9_3_7_11
    · exact childReject_of_state (by decide +kernel) part9_3_7_13

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.part9_3_7
