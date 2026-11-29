import StableMembership
import ColorCert2_0Done

namespace OMA.UnitaryForest.Base10.StableFam2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 19, 4111] [7, 31, 223, 991, 1783, 7927]=[44] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask9 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 19, 4111] 6359) (sg : St G [7, 31, 223, 991, 1783, 7927] 6359) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C2_0.closed (stable_right (l:=1187131838700114204670607) (h:=1187131838700114323383792) C.right (fun p hp => C.eligible p (C.rsub hp)) hm C.lower C.upper (by decide +kernel) (by decide +kernel)) sg
end OMA.UnitaryForest.Base10.StableFam2
