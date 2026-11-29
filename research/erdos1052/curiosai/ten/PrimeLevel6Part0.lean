import CunninghamPrimes
import PrimeLevel0Part5
import PrimeLevel1Part2
import PrimeLevel5Part0

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_13425464222423304875744449 : Nat.Prime 13425464222423304875744449 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,6), (3,1), (11,1), (71,1), (89531744974547220949,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_89531744974547220949

theorem prime_393286008069307250118817 : Nat.Prime 393286008069307250118817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,1), (585247035817421503153,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_585247035817421503153

theorem prime_7771646317471635593256655841281 : Nat.Prime 7771646317471635593256655841281 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,11), (3,2), (5,1), (7,1), (47,1), (256315378483819457414377,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_256315378483819457414377

theorem prime_97431765622634506378795559 : Nat.Prime 97431765622634506378795559 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (13,1), (32609,1), (114918445854535801087,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_32609
  · exact prime_114918445854535801087

theorem prime_460233616861852066165180033789571 : Nat.Prime 460233616861852066165180033789571 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (7,1), (19,1), (367,1), (5623,1), (167684356644379501823569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_367
  · exact prime_5623
  · exact prime_167684356644379501823569

theorem prime_1171175995519938934637486085538049 : Nat.Prime 1171175995519938934637486085538049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (13,1), (509,1), (691386766283778368358422249,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_509
  · exact prime_691386766283778368358422249

theorem prime_8103467492759792327149800361564410265219 : Nat.Prime 8103467492759792327149800361564410265219 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (7,2), (23,1), (89,1), (683,1), (6571488660028563369332066154149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_683
  · exact prime_6571488660028563369332066154149

theorem prime_91253049030627920515242731 : Nat.Prime 91253049030627920515242731 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,1), (1303614986151827435932039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1303614986151827435932039

theorem prime_187072209578355573530071639244871112681892570202113 : Nat.Prime 187072209578355573530071639244871112681892570202113 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,84), (167,1), (57912614113275649087721,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_57912614113275649087721

end OMA.TenPrimes
