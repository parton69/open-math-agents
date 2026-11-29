import StableMembership
import ColorCert3_6Done

namespace OMA.UnitaryForest.Base10.StableFam3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 7, 19, 31, 223, 991, 1783, 4111, 8191] []=[889] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask31 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 7, 19, 31, 223, 991, 1783, 4111, 8191] 6199) (sg : St G [] 6199) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C3_6.closed (stable_right (l:=1000155438798991910565905) (h:=1000155438798992010581449) C.right (fun p hp => C.eligible p (C.rsub hp)) hm C.lower C.upper (by decide +kernel) (by decide +kernel)) sg
end OMA.UnitaryForest.Base10.StableFam3
