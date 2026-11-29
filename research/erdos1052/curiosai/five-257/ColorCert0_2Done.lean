import ColorCert0_2Part0
namespace OMA.UnitaryForest.Base10.C0_2
theorem closed {P : Finset ℕ} (E : ColorEvidence P (1999689170716946428232005/10^24) (1999689170716946428232006/10^24)) (h : St P [3, 5, 7, 19, 31, 223, 607, 3967] 5057) : False := by
  have h0 : Reachable P [([3, 5, 7, 19, 31, 223, 607, 3967],5057)] := ⟨([3, 5, 7, 19, 31, 223, 607, 3967],5057),by simp,h⟩
  have h1 := block_0 E h0
  have h2 := block_1 E h1
  have h3 := block_2 E h2
  have h4 := block_3 E h3
  have h5 := block_4 E h4
  simpa [Reachable] using h5
#print axioms closed
end OMA.UnitaryForest.Base10.C0_2
