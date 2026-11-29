import StableMembership

namespace OMA.UnitaryForest.Base10.StableFam3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [31, 991, 8191] [3, 5, 7, 19, 223, 1783, 4111]=[] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask20 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [31, 991, 8191] 6199) (sg : St G [3, 5, 7, 19, 223, 1783, 4111] 6199) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp at hd'
end OMA.UnitaryForest.Base10.StableFam3
