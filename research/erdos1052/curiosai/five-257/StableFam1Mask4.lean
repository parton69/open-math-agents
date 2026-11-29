import StableMembership
import ColorCert1_4Done

namespace OMA.UnitaryForest.Base10.StableFam1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ds : viableBands [31] [3, 5, 7, 19, 223, 607, 4111]=[703] := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask4 {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (sf : St F [31] 4841) (sg : St G [3, 5, 7, 19, 223, 607, 4111] 4841) : False := by
  have hd' := C.mem_stable hd he hm sf sg
  rw [ds] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  · exact C1_4.closed (stable_left (l:=1032356971672972505015282) (h:=1032356971672972505015283) C.left (fun p hp => C.eligible p (C.lsub hp)) hm (by decide +kernel)) sf
end OMA.UnitaryForest.Base10.StableFam1
