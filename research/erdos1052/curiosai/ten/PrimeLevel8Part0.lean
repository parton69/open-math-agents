import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel2Part2
import PrimeLevel7Part0

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_739629398215461986863452049897 : Nat.Prime 739629398215461986863452049897 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (653,1), (15731440322772290004752681,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_653
  · exact prime_15731440322772290004752681

theorem prime_4347868190665879373495950562775707707143803 : Nat.Prime 4347868190665879373495950562775707707143803 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (73,1), (179,1), (48094147,1), (3459220582653043210891821446749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_48094147
  · exact prime_3459220582653043210891821446749

end OMA.TenPrimes
