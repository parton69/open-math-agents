import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part5
import PrimeLevel1Part0
import PrimeLevel1Part2
import PrimeLevel1Part3

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_8429883716413 : Nat.Prime 8429883716413 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (101,1), (2318449867,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_2318449867

theorem prime_176127414389 : Nat.Prime 176127414389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (21991,1), (2002267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_21991
  · exact prime_2002267

theorem prime_323335919 : Nat.Prime 323335919 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (9467,1), (17077,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_9467
  · exact prime_17077

theorem prime_25106933 : Nat.Prime 25106933 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (6276733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_6276733

theorem prime_98443 : Nat.Prime 98443 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (1823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1823

theorem prime_375361289 : Nat.Prime 375361289 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (23,1), (97,1), (21031,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_21031

theorem prime_1326357793 : Nat.Prime 1326357793 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (4605409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_4605409

theorem prime_18352749034766639 : Nat.Prime 18352749034766639 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (101,1), (181,1), (45667,1), (10991797,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_45667
  · exact prime_10991797

theorem prime_489734067221899 : Nat.Prime 489734067221899 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (103,1), (7603,1), (104228587,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_7603
  · exact prime_104228587

theorem prime_34270993 : Nat.Prime 34270993 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,3), (7,2), (1619,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1619

theorem prime_37169279654389 : Nat.Prime 37169279654389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (17,1), (907,1), (28697803,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_907
  · exact prime_28697803

theorem prime_112268501327 : Nat.Prime 112268501327 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (659,1), (85180957,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_659
  · exact prime_85180957

theorem prime_8540621 : Nat.Prime 8540621 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (11,1), (38821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_38821

theorem prime_10211083 : Nat.Prime 10211083 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (243121,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_243121

theorem prime_1772303994379887829769795077302561451 : Nat.Prime 1772303994379887829769795077302561451 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,2), (5,2), (7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (151,1), (331,1), (1321,1), (768614336404564651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_61
  · exact prime_151
  · exact OMA.CunninghamPrimes.prime_331
  · exact prime_1321
  · exact prime_768614336404564651

theorem prime_22165207135937 : Nat.Prime 22165207135937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (659,1), (1217,1), (431833,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_659
  · exact OMA.CunninghamPrimes.prime_1217
  · exact prime_431833

theorem prime_11962997 : Nat.Prime 11962997 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (2990749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2990749

theorem prime_382642354249 : Nat.Prime 382642354249 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (7,1), (11,1), (547,1), (378533,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_547
  · exact prime_378533

theorem prime_6113142872404227834840443898241613032969 : Nat.Prime 6113142872404227834840443898241613032969 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,2), (7,1), (23,1), (67,1), (89,1), (509,1), (683,1), (20857,1), (599479,1), (20345907364240363,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_67
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_509
  · exact OMA.CunninghamPrimes.prime_683
  · exact prime_20857
  · exact prime_599479
  · exact prime_20345907364240363

theorem prime_81349 : Nat.Prime 81349 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (6779,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_6779

theorem prime_48094147 : Nat.Prime 48094147 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (107,1), (24971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_107
  · exact prime_24971

theorem prime_1777483 : Nat.Prime 1777483 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7,1), (14107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_14107

theorem prime_19628971 : Nat.Prime 19628971 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (73,1), (8963,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_8963

end OMA.TenPrimes
