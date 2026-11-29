import StableMembership
import ColorCert0_1Done

namespace OMA.UnitaryForest.Base10.StableFam0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 19, 607] [7, 31, 223, 3967]=[577] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask1 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 19, 607] 5057) (sg : St G [7, 31, 223, 3967] 5057) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C0_1.closed (stable_right (l:=1185392541229243022405905) (h:=1185392541229243140945160) C.right (fun p hp => C.eligible p (C.rsub hp)) hm C.lower C.upper (by decide +kernel) (by decide +kernel)) sg
end OMA.UnitaryForest.Base10.StableFam0
