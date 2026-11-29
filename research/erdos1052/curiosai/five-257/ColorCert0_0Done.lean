import ColorCert0_0Part0
namespace OMA.UnitaryForest.Base10.C0_0
theorem closed {P : Finset ℕ} (E : ColorEvidence P (1148060551140276233805819/10^24) (1148060551140276348611875/10^24)) (h : St P [7, 223] 5057) : False := by
  have h0 : Reachable P [([7, 223],5057)] := ⟨([7, 223],5057),by simp,h⟩
  have h1 := block_0 E h0
  have h2 := block_1 E h1
  have h3 := block_2 E h2
  have h4 := block_3 E h3
  have h5 := block_4 E h4
  have h6 := block_5 E h5
  have h7 := block_6 E h6
  simpa [Reachable] using h7
#print axioms closed
end OMA.UnitaryForest.Base10.C0_0
