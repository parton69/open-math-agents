import StableMembership
import ColorCert2_2Done

namespace OMA.UnitaryForest.Base10.StableFam2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927] []=[889] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask15 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 7, 19, 31, 223, 991, 1783, 4111, 7927] 6359) (sg : St G [] 6359) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C2_2.closed (stable_left (l:=1999689170716946428232005) (h:=1999689170716946428232006) C.left (fun p hp => C.eligible p (C.lsub hp)) hm (by decide +kernel)) sf
end OMA.UnitaryForest.Base10.StableFam2
