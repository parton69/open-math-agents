import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_907 : Nat.Prime 907 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_151

theorem prime_1307 : Nat.Prime 1307 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (653,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_653

theorem prime_1619 : Nat.Prime 1619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (809,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_809

theorem prime_1867 : Nat.Prime 1867 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_311

theorem prime_2417 : Nat.Prime 2417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_151

theorem prime_3833 : Nat.Prime 3833 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_479

theorem prime_5323 : Nat.Prime 5323 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_887

theorem prime_5449 : Nat.Prime 5449 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_227

theorem prime_6221 : Nat.Prime 6221 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_311

theorem prime_9137 : Nat.Prime 9137 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_571

theorem prime_11633 : Nat.Prime 11633 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_727

theorem prime_21149 : Nat.Prime 21149 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (17,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_311

theorem prime_21193 : Nat.Prime 21193 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_883

theorem prime_22291 : Nat.Prime 22291 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (743,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_743

theorem prime_38321 : Nat.Prime 38321 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_479

theorem prime_64067 : Nat.Prime 64067 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (103,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_311

theorem prime_67219 : Nat.Prime 67219 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,1), (17,1), (659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_659

theorem prime_71293 : Nat.Prime 71293 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (13,1), (457,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_457

theorem prime_83537 : Nat.Prime 83537 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (23,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_227

theorem prime_86171 : Nat.Prime 86171 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (7,1), (1231,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1231

theorem prime_99577 : Nat.Prime 99577 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_461

theorem prime_110641 : Nat.Prime 110641 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,4), (3,1), (5,1), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_461

theorem prime_252181 : Nat.Prime 252181 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,3), (5,1), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_467

theorem prime_284689 : Nat.Prime 284689 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,3), (659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_659

theorem prime_294923 : Nat.Prime 294923 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (167,1), (883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_883

theorem prime_297371 : Nat.Prime 297371 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (131,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_227

theorem prime_340321 : Nat.Prime 340321 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,5), (3,1), (5,1), (709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_709

theorem prime_500177 : Nat.Prime 500177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (43,1), (727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_727

theorem prime_830833 : Nat.Prime 830833 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,4), (3,1), (19,1), (911,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_911

theorem prime_942827 : Nat.Prime 942827 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (599,1), (787,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_599
  · exact prime_787

theorem prime_994769 : Nat.Prime 994769 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (79,1), (787,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_787

theorem prime_1210483 : Nat.Prime 1210483 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7,1), (13,1), (739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_739

theorem prime_1372981 : Nat.Prime 1372981 := by
  apply OMA.Pratt.verify (g := 26) (fs := [(2,2), (3,1), (5,1), (7,2), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_467

theorem prime_1681003 : Nat.Prime 1681003 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,2), (47,1), (1987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_1987

theorem prime_2465171 : Nat.Prime 2465171 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (17,2), (853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_853

theorem prime_2769467 : Nat.Prime 2769467 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (337,1), (587,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_337
  · exact prime_587

theorem prime_3033169 : Nat.Prime 3033169 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (29,1), (2179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_2179

theorem prime_3456749 : Nat.Prime 3456749 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (61,1), (457,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_61
  · exact prime_457

theorem prime_3740281 : Nat.Prime 3740281 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,3), (3,1), (5,1), (71,1), (439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_439

theorem prime_3827221 : Nat.Prime 3827221 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (227,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_227
  · exact OMA.CunninghamPrimes.prime_281

theorem prime_4087873 : Nat.Prime 4087873 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,2), (47,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_151

theorem prime_2459 : Nat.Prime 2459 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1229

theorem prime_4343579 : Nat.Prime 4343579 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (37,1), (79,1), (743,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_743

theorem prime_4363297 : Nat.Prime 4363297 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,1), (43,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_151

theorem prime_4570409 : Nat.Prime 4570409 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (647,1), (883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_647
  · exact prime_883

theorem prime_4940417 : Nat.Prime 4940417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (13,1), (2969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_2969

theorem prime_5521693 : Nat.Prime 5521693 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (11,1), (59,1), (709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_709

theorem prime_17449 : Nat.Prime 17449 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,3), (3,1), (727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_727

theorem prime_7623851 : Nat.Prime 7623851 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,2), (13,1), (37,1), (317,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_317

theorem prime_7807049 : Nat.Prime 7807049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (163,1), (5987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_163
  · exact prime_5987

theorem prime_9021769 : Nat.Prime 9021769 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (7,1), (83,1), (647,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_647

theorem prime_9084611 : Nat.Prime 9084611 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (37,1), (43,1), (571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_571

theorem prime_10049443 : Nat.Prime 10049443 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (13,1), (19,1), (6781,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_6781

theorem prime_10474693 : Nat.Prime 10474693 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (271,1), (3221,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_271
  · exact prime_3221

theorem prime_13453337 : Nat.Prime 13453337 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (277,1), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_277
  · exact prime_467

theorem prime_1487 : Nat.Prime 1487 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (743,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_743

theorem prime_7207 : Nat.Prime 7207 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1201,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1201

theorem prime_14968673 : Nat.Prime 14968673 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (509,1), (919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_509
  · exact prime_919

theorem prime_15594629 : Nat.Prime 15594629 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (7,1), (241,1), (2311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_2311

theorem prime_16233337 : Nat.Prime 16233337 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (7,1), (31,1), (1039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_1039

theorem prime_5483 : Nat.Prime 5483 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (2741,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2741

theorem prime_18754643 : Nat.Prime 18754643 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (229,1), (40949,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_40949

theorem prime_22366891 : Nat.Prime 22366891 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (7,1), (13,1), (2731,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_2731

theorem prime_25781083 : Nat.Prime 25781083 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (37,1), (116131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_116131

theorem prime_28136651 : Nat.Prime 28136651 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,2), (37,1), (67,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_67
  · exact prime_227

theorem prime_29167 : Nat.Prime 29167 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (4861,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_4861

theorem prime_5813 : Nat.Prime 5813 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1453,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1453

theorem prime_39594977 : Nat.Prime 39594977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (29,1), (42667,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_42667

theorem prime_47392381 : Nat.Prime 47392381 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,1), (7,1), (29,1), (1297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_1297

theorem prime_48912491 : Nat.Prime 48912491 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (5,1), (11,1), (23,1), (19333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_19333

theorem prime_14713 : Nat.Prime 14713 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_613

theorem prime_3119 : Nat.Prime 3119 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (1559,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1559

theorem prime_82471201 : Nat.Prime 82471201 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,5), (3,1), (5,2), (7,1), (4909,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_4909

theorem prime_83132849 : Nat.Prime 83132849 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (47,1), (227,1), (487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_227
  · exact OMA.CunninghamPrimes.prime_487

theorem prime_91568909 : Nat.Prime 91568909 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (41,1), (281,1), (1987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_281
  · exact prime_1987

theorem prime_105108859 : Nat.Prime 105108859 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (17,1), (53,1), (6481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_6481

theorem prime_131282633 : Nat.Prime 131282633 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (349,1), (3617,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_349
  · exact prime_3617

theorem prime_141512291 : Nat.Prime 141512291 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (127,1), (111427,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_127
  · exact prime_111427

theorem prime_43987 : Nat.Prime 43987 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7331,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_7331

theorem prime_223318747 : Nat.Prime 223318747 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7,1), (167,1), (10613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_10613

theorem prime_229668251 : Nat.Prime 229668251 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,3), (7,1), (37,1), (3547,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_3547

theorem prime_267946153 : Nat.Prime 267946153 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (41,1), (317,1), (859,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_317
  · exact OMA.CunninghamPrimes.prime_859

theorem prime_269665073 : Nat.Prime 269665073 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (131,1), (128657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_128657

theorem prime_272010961 : Nat.Prime 272010961 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,4), (5,1), (13,1), (3229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_3229

theorem prime_326330579 : Nat.Prime 326330579 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (23,2), (139,1), (317,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_317

theorem prime_344759057 : Nat.Prime 344759057 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (101,1), (317,1), (673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_317
  · exact OMA.CunninghamPrimes.prime_673

theorem prime_346637323 : Nat.Prime 346637323 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (911,1), (21139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_911
  · exact prime_21139

theorem prime_360197837 : Nat.Prime 360197837 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (17,1), (257,1), (20611,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_257
  · exact prime_20611

theorem prime_366994123 : Nat.Prime 366994123 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (11,1), (599,1), (9283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_599
  · exact prime_9283

theorem prime_394783681 : Nat.Prime 394783681 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,1), (5,1), (411233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_411233

theorem prime_417817067 : Nat.Prime 417817067 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (757,1), (275969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_757
  · exact prime_275969

theorem prime_432655397 : Nat.Prime 432655397 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (331,1), (326779,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_331
  · exact prime_326779

theorem prime_4157 : Nat.Prime 4157 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1039

theorem prime_55229 : Nat.Prime 55229 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13807,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_13807

theorem prime_129401 : Nat.Prime 129401 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,2), (647,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_647

theorem prime_581874971 : Nat.Prime 581874971 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,1), (73,1), (157,1), (5077,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_157
  · exact prime_5077

theorem prime_122503 : Nat.Prime 122503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (17,1), (1201,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_1201

theorem prime_636190001 : Nat.Prime 636190001 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,4), (113,1), (563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_563

theorem prime_642811237 : Nat.Prime 642811237 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (131,1), (408913,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_408913

theorem prime_694512857 : Nat.Prime 694512857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (227,1), (281,1), (1361,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_227
  · exact OMA.CunninghamPrimes.prime_281
  · exact prime_1361

theorem prime_715827883 : Nat.Prime 715827883 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (7,1), (11,1), (31,1), (151,1), (331,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_151
  · exact OMA.CunninghamPrimes.prime_331

theorem prime_730685377 : Nat.Prime 730685377 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,6), (3,2), (31,1), (151,1), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_151
  · exact OMA.CunninghamPrimes.prime_271

theorem prime_765373489 : Nat.Prime 765373489 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,4), (3,1), (11,1), (59,1), (79,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_311

theorem prime_1153613 : Nat.Prime 1153613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (288403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_288403

theorem prime_827467009 : Nat.Prime 827467009 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,8), (3,1), (191,1), (5641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_191
  · exact prime_5641

theorem prime_25367 : Nat.Prime 25367 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (1153,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_1153

theorem prime_1249678499 : Nat.Prime 1249678499 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (29,1), (307,1), (70183,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_307
  · exact prime_70183

theorem prime_1301260549 : Nat.Prime 1301260549 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,2), (3,1), (7,1), (37,1), (179,1), (2339,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_2339

theorem prime_1345517777 : Nat.Prime 1345517777 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (139,1), (223,1), (2713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_139
  · exact OMA.CunninghamPrimes.prime_223
  · exact prime_2713

theorem prime_20897 : Nat.Prime 20897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (653,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_653

theorem prime_18367 : Nat.Prime 18367 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (3061,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_3061

theorem prime_2014093267 : Nat.Prime 2014093267 := by
  apply OMA.Pratt.verify (g := 22) (fs := [(2,1), (3,1), (41,1), (59,1), (151,1), (919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_151
  · exact prime_919

theorem prime_878539 : Nat.Prime 878539 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (146423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_146423

theorem prime_2513690593 : Nat.Prime 2513690593 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,3), (97,1), (787,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_787

theorem prime_4229 : Nat.Prime 4229 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_151

theorem prime_3138112889 : Nat.Prime 3138112889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (31,1), (719,1), (17599,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_719
  · exact prime_17599

theorem prime_6947 : Nat.Prime 6947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_151

theorem prime_28307 : Nat.Prime 28307 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (14153,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_14153

theorem prime_3692022713 : Nat.Prime 3692022713 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (7,1), (29,1), (109,1), (20857,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_20857

theorem prime_4668478921 : Nat.Prime 4668478921 := by
  apply OMA.Pratt.verify (g := 47) (fs := [(2,3), (3,2), (5,1), (7,2), (383,1), (691,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_383
  · exact OMA.CunninghamPrimes.prime_691

end OMA.TenPrimes
