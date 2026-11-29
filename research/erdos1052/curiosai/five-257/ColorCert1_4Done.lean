import ColorCert1_4Part0
import ColorCert1_4Part1
namespace OMA.UnitaryForest.Base10.C1_4
theorem closed {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24)) (h : St P [31] 4841) : False := by
  have h0 : Reachable P [([31],4841)] := ⟨([31],4841),by simp,h⟩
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
  have h18 := block_17 E h17
  simpa [Reachable] using h18
#print axioms closed
end OMA.UnitaryForest.Base10.C1_4
