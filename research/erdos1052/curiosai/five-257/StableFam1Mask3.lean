import StableMembership
import ColorCert1_0Done

namespace OMA.UnitaryForest.Base10.StableFam1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [3, 5, 7, 19, 223, 607] [31, 4111]=[186] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask3 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [3, 5, 7, 19, 223, 607] 4841) (sg : St G [31, 4111] 4841) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C1_0.closed (stable_right (l:=1032517440000780277698537) (h:=1032517440000780380950282) C.right (fun p hp => C.eligible p (C.rsub hp)) hm C.lower C.upper (by decide +kernel) (by decide +kernel)) sg
end OMA.UnitaryForest.Base10.StableFam1
