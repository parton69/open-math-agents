import CunninghamPrimes
import PrimeLevel0Part1
import PrimeLevel0Part3
import PrimeLevel0Part4
import PrimeLevel0Part5
import PrimeLevel1Part3
import PrimeLevel2Part1
import PrimeLevel2Part2

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_17242531691460629809 : Nat.Prime 17242531691460629809 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (59,1), (6088464580318019,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_6088464580318019

theorem prime_90291822769703 : Nat.Prime 90291822769703 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (45145911384851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_45145911384851

theorem prime_16227943740986639671 : Nat.Prime 16227943740986639671 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,1), (11897,1), (15155962512479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_11897
  · exact prime_15155962512479

theorem prime_88264012432751 : Nat.Prime 88264012432751 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,3), (7,1), (11,1), (349,1), (13137947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_349
  · exact prime_13137947

theorem prime_1035435153039281 : Nat.Prime 1035435153039281 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (7,1), (23,1), (34759,1), (2312809,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_34759
  · exact prime_2312809

theorem prime_22481127512575175864234185190299 : Nat.Prime 22481127512575175864234185190299 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (37,1), (211,1), (569,1), (16306547,1), (17241979782471361,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_211
  · exact OMA.CunninghamPrimes.prime_569
  · exact prime_16306547
  · exact prime_17241979782471361

theorem prime_100124927214578975525027 : Nat.Prime 100124927214578975525027 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,2), (197,1), (277,1), (2221,1), (8429883716413,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_197
  · exact OMA.CunninghamPrimes.prime_277
  · exact prime_2221
  · exact prime_8429883716413

theorem prime_3522548287781 : Nat.Prime 3522548287781 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (176127414389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_176127414389

theorem prime_9700077571 : Nat.Prime 9700077571 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (5,1), (323335919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_323335919

theorem prime_4251671312269637715505853 : Nat.Prime 4251671312269637715505853 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (13,1), (283,1), (14207,1), (17077,1), (47431,1), (25106933,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_283
  · exact prime_14207
  · exact prime_17077
  · exact prime_47431
  · exact prime_25106933

theorem prime_5875142473519530662461 : Nat.Prime 5875142473519530662461 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (41,1), (79,1), (281,1), (557,1), (98443,1), (1962049,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_79
  · exact OMA.CunninghamPrimes.prime_281
  · exact OMA.CunninghamPrimes.prime_557
  · exact prime_98443
  · exact prime_1962049

theorem prime_3209488093902960227251 : Nat.Prime 3209488093902960227251 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (5,3), (31,1), (40862113,1), (375361289,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_40862113
  · exact prime_375361289

theorem prime_29457403856038493 : Nat.Prime 29457403856038493 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (29,1), (191459,1), (1326357793,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_191459
  · exact prime_1326357793

theorem prime_13775694692898492184744709216599873 : Nat.Prime 13775694692898492184744709216599873 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (79,1), (181,1), (46171,1), (5921561,1), (18352749034766639,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_79
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_46171
  · exact prime_5921561
  · exact prime_18352749034766639

theorem prime_8815213209994183 : Nat.Prime 8815213209994183 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (489734067221899,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_489734067221899

theorem prime_34033153146917030767 : Nat.Prime 34033153146917030767 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,4), (11,1), (34270993,1), (557272741,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_34270993
  · exact prime_557272741

theorem prime_1255310220093339997182611 : Nat.Prime 1255310220093339997182611 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,1), (31,1), (67,1), (149,1), (1559,1), (37169279654389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_67
  · exact OMA.CunninghamPrimes.prime_149
  · exact prime_1559
  · exact prime_37169279654389

theorem prime_1104241798721498452291 : Nat.Prime 1104241798721498452291 := by
  apply OMA.Pratt.verify (g := 12) (fs := [(2,1), (3,4), (5,1), (11,1), (113,1), (9769,1), (112268501327,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_9769
  · exact prime_112268501327

theorem prime_921525707911840587390617330886362701 : Nat.Prime 921525707911840587390617330886362701 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,3), (5,2), (13,1), (89,1), (137,1), (174091,1), (8540621,1), (1448184834215099,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_174091
  · exact prime_8540621
  · exact prime_1448184834215099

theorem prime_168136062961000623237172409 : Nat.Prime 168136062961000623237172409 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (68737,1), (4605893,1), (6501217,1), (10211083,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_68737
  · exact prime_4605893
  · exact prime_6501217
  · exact prime_10211083

theorem prime_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (5,1), (11,1), (19,1), (83,1), (1325771,1), (22165207135937,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_1325771
  · exact prime_22165207135937

theorem prime_24000692995917783074068093 : Nat.Prime 24000692995917783074068093 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,7), (41,1), (5441,1), (32141,1), (382642354249,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_5441
  · exact prime_32141
  · exact prime_382642354249

theorem prime_28634849 : Nat.Prime 28634849 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (11,1), (81349,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_81349

theorem prime_10277406707 : Nat.Prime 10277406707 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,2), (59,1), (1777483,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_1777483

theorem prime_2812085643403 : Nat.Prime 2812085643403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (7,1), (379,1), (19628971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_379
  · exact prime_19628971

end OMA.TenPrimes
