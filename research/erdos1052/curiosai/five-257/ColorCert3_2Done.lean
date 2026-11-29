import ColorCert3_2Part0
namespace OMA.UnitaryForest.Base10.C3_2
theorem closed {P : Finset ℕ} (E : ColorEvidence P (1033354958494541392475418/10^24) (1033354958494541495810915/10^24)) (h : St P [31, 991] 6199) : False := by
  have h0 : Reachable P [([31, 991],6199)] := ⟨([31, 991],6199),by simp,h⟩
  have h1 := block_0 E h0
  simpa [Reachable] using h1
#print axioms closed
end OMA.UnitaryForest.Base10.C3_2
