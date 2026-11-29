import CunninghamPrimes
import PrimeLevel6Part0

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_15731440322772290004752681 : Nat.Prime 15731440322772290004752681 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (393286008069307250118817,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_393286008069307250118817

theorem prime_432363203127002885506543172618401 : Nat.Prime 432363203127002885506543172618401 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,5), (3,1), (5,2), (43,2), (97431765622634506378795559,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_97431765622634506378795559

theorem prime_3459220582653043210891821446749 : Nat.Prime 3459220582653043210891821446749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,6), (13,1), (91253049030627920515242731,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_91253049030627920515242731

end OMA.TenPrimes
