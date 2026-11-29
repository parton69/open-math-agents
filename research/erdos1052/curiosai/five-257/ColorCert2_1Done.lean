import ColorCert2_1Part0
import ColorCert2_1Part1
namespace OMA.UnitaryForest.Base10.C2_1
theorem closed {P : Finset ℕ} (E : ColorEvidence P (1740656473564763200836475/10^24) (1740656473564763200836476/10^24)) (h : St P [3, 5, 19, 31, 991, 7927] 6359) : False := by
  have h0 : Reachable P [([3, 5, 19, 31, 991, 7927],6359)] := ⟨([3, 5, 19, 31, 991, 7927],6359),by simp,h⟩
  have h1 := block_0 E h0
  have h2 := block_1 E h1
  have h3 := block_2 E h2
  have h4 := block_3 E h3
  have h5 := block_4 E h4
  have h6 := block_5 E h5
  have h7 := block_6 E h6
  have h8 := block_7 E h7
  have h9 := block_8 E h8
  have h10 := block_9 E h9
  have h11 := block_10 E h10
  have h12 := block_11 E h11
  have h13 := block_12 E h12
  have h14 := block_13 E h13
  have h15 := block_14 E h14
  have h16 := block_15 E h15
  have h17 := block_16 E h16
  simpa [Reachable] using h17
#print axioms closed
end OMA.UnitaryForest.Base10.C2_1
