import StableMembership
import ColorCert1_2Done

namespace OMA.UnitaryForest.Base10.StableFam1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 19, 31, 607, 4111] [7, 223]=[391] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask13 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 19, 31, 607, 4111] 4841) (sg : St G [7, 223] 4841) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C1_2.closed (stable_right (l:=1148060551140276233805819) (h:=1148060551140276348611875) C.right (fun p hp => C.eligible p (C.rsub hp)) hm C.lower C.upper (by decide +kernel) (by decide +kernel)) sg
end OMA.UnitaryForest.Base10.StableFam1
