import ColorCert2_0Part0
namespace OMA.UnitaryForest.Base10.C2_0
theorem closed {P : Finset ℕ} (E : ColorEvidence P (1187131838700114204670607/10^24) (1187131838700114323383792/10^24)) (h : St P [7, 31, 223, 991, 1783, 7927] 6359) : False := by
  have h0 : Reachable P [([7, 31, 223, 991, 1783, 7927],6359)] := ⟨([7, 31, 223, 991, 1783, 7927],6359),by simp,h⟩
  have h1 := block_0 E h0
  have h2 := block_1 E h1
  have h3 := block_2 E h2
  have h4 := block_3 E h3
  have h5 := block_4 E h4
  have h6 := block_5 E h5
  have h7 := block_6 E h6
  have h8 := block_7 E h7
  have h9 := block_8 E h8
  simpa [Reachable] using h9
#print axioms closed
end OMA.UnitaryForest.Base10.C2_0
