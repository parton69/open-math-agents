import StableMembership
import ColorCert3_1Done

namespace OMA.UnitaryForest.Base10.StableFam3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [7, 223, 1783, 8191] [3, 5, 19, 31, 991, 4111]=[320] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask18 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [7, 223, 1783, 8191] 6199) (sg : St G [3, 5, 19, 31, 991, 4111] 6199) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C3_1.closed (stable_left (l:=1148813221382906951198596) (h:=1148813221382906951198597) C.left (fun p hp => C.eligible p (C.lsub hp)) hm (by decide +kernel)) sf
end OMA.UnitaryForest.Base10.StableFam3
