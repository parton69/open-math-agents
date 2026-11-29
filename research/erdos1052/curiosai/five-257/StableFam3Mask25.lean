import StableMembership

namespace OMA.UnitaryForest.Base10.StableFam3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 19, 4111, 8191] [7, 31, 223, 991, 1783]=[] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask25 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 19, 4111, 8191] 6199) (sg : St G [7, 31, 223, 991, 1783] 6199) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp at hd'
end OMA.UnitaryForest.Base10.StableFam3
