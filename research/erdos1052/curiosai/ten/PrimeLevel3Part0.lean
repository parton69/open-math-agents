import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3
import PrimeLevel0Part4
import PrimeLevel0Part5
import PrimeLevel1Part1
import PrimeLevel1Part2
import PrimeLevel1Part3
import PrimeLevel2Part0
import PrimeLevel2Part1

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_160465489 : Nat.Prime 160465489 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (19,1), (175949,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_175949

theorem prime_489333371 : Nat.Prime 489333371 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (443,1), (110459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_443
  · exact prime_110459

theorem prime_529510939 : Nat.Prime 529510939 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (11,1), (31,1), (258803,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_258803

theorem prime_1079423677 : Nat.Prime 1079423677 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (197,1), (152203,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_152203

theorem prime_3536450843 : Nat.Prime 3536450843 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (359,1), (4925419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_359
  · exact prime_4925419

theorem prime_11281292593 : Nat.Prime 11281292593 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (163,1), (1441883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_163
  · exact prime_1441883

theorem prime_13455809771 : Nat.Prime 13455809771 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (13,1), (83,1), (1247063,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_1247063

theorem prime_27920807689 : Nat.Prime 27920807689 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (29,1), (37,1), (1084219,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_1084219

theorem prime_168749965921 : Nat.Prime 168749965921 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,5), (3,1), (5,1), (23,1), (15285323,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_15285323

theorem prime_141867721 : Nat.Prime 141867721 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,3), (5,1), (17,1), (7727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_7727

theorem prime_1533926272849 : Nat.Prime 1533926272849 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (547,1), (58421933,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_547
  · exact prime_58421933

theorem prime_2065901569 : Nat.Prime 2065901569 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,11), (3,1), (336247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_336247

theorem prime_6713103182899 : Nat.Prime 6713103182899 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (3,1), (7,1), (67,1), (2385608807,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_67
  · exact prime_2385608807

theorem prime_14641916303149 : Nat.Prime 14641916303149 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,2), (3,1), (101,1), (149,1), (523,1), (155027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_149
  · exact OMA.CunninghamPrimes.prime_523
  · exact prime_155027

theorem prime_15500487753323 : Nat.Prime 15500487753323 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (13,1), (113,1), (479623979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_479623979

theorem prime_347433083 : Nat.Prime 347433083 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (173716541,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_173716541

theorem prime_18455044087121 : Nat.Prime 18455044087121 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (211,1), (1093308299,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_211
  · exact prime_1093308299

theorem prime_857029 : Nat.Prime 857029 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (71419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_71419

theorem prime_37452571239931 : Nat.Prime 37452571239931 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,2), (11,1), (211,1), (431,1), (25469,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_211
  · exact OMA.CunninghamPrimes.prime_431
  · exact prime_25469

theorem prime_1864393463 : Nat.Prime 1864393463 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (47,1), (19833973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_19833973

theorem prime_76392570609857 : Nat.Prime 76392570609857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (23,1), (51897126773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_51897126773

theorem prime_76554648784441 : Nat.Prime 76554648784441 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,3), (3,2), (5,1), (199,1), (1068602021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_199
  · exact prime_1068602021

theorem prime_1861971211 : Nat.Prime 1861971211 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (11,1), (23,1), (81773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_81773

theorem prime_111719734852571 : Nat.Prime 111719734852571 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (13,1), (41,1), (20960550629,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_20960550629

theorem prime_86896987 : Nat.Prime 86896987 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (1316621,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_1316621

theorem prime_242099935645987 : Nat.Prime 242099935645987 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (11,1), (17,1), (71925114571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_71925114571

theorem prime_593914915675537 : Nat.Prime 593914915675537 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (7,1), (13,1), (43,1), (46679,1), (67741,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_46679
  · exact prime_67741

theorem prime_834490119087067 : Nat.Prime 834490119087067 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (13,1), (23,1), (4447,1), (104599987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_4447
  · exact prime_104599987

theorem prime_86650263533 : Nat.Prime 86650263533 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (3094652269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_3094652269

theorem prime_1369379108017267 : Nat.Prime 1369379108017267 := by
  apply OMA.Pratt.verify (g := 22) (fs := [(2,1), (3,1), (389,1), (586709129399,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_389
  · exact prime_586709129399

theorem prime_1375897917513661 : Nat.Prime 1375897917513661 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (19,2), (443,1), (143391707,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_443
  · exact prime_143391707

theorem prime_2036829768181123 : Nat.Prime 2036829768181123 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (443,1), (766301643409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_443
  · exact prime_766301643409

theorem prime_27601513 : Nat.Prime 27601513 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (1150063,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1150063

theorem prime_1174847646803 : Nat.Prime 1174847646803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17,1), (109,1), (317012317,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_317012317

theorem prime_3556355492892313 : Nat.Prime 3556355492892313 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,2), (11,1), (53,1), (67,1), (1264530511,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_53
  · exact OMA.CunninghamPrimes.prime_67
  · exact prime_1264530511

theorem prime_6012271351 : Nat.Prime 6012271351 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,2), (13360603,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_13360603

theorem prime_13194317913029593 : Nat.Prime 13194317913029593 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (41,1), (53,1), (252997352221,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_252997352221

theorem prime_33961365931 : Nat.Prime 33961365931 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (1132045531,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1132045531

theorem prime_3257277467 : Nat.Prime 3257277467 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1628638733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1628638733

theorem prime_953743398479 : Nat.Prime 953743398479 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (13,2), (2821726031,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_2821726031

theorem prime_1465691771279 : Nat.Prime 1465691771279 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (23,1), (43,1), (105856693,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_105856693

theorem prime_38257184231365987 : Nat.Prime 38257184231365987 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (17,1), (127,1), (137,1), (821,1), (8752339,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_127
  · exact OMA.CunninghamPrimes.prime_137
  · exact OMA.CunninghamPrimes.prime_821
  · exact prime_8752339

theorem prime_4353761 : Nat.Prime 4353761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (27211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_27211

theorem prime_212780015855109121 : Nat.Prime 212780015855109121 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,10), (3,1), (5,1), (11,1), (19,1), (66281653663,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_66281653663

theorem prime_1252312169 : Nat.Prime 1252312169 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5569,1), (28109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_5569
  · exact prime_28109

theorem prime_41036248601 : Nat.Prime 41036248601 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (5,2), (37,1), (5545439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_5545439

theorem prime_522114085011580241 : Nat.Prime 522114085011580241 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (5,1), (29,1), (283,1), (563,1), (1412480933,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_283
  · exact prime_563
  · exact prime_1412480933

theorem prime_541028249071570661 : Nat.Prime 541028249071570661 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (5,1), (353,1), (76632896469061,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_353
  · exact prime_76632896469061

theorem prime_1348959352853811313 : Nat.Prime 1348959352853811313 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,2), (197,1), (3987311,1), (11925869,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_3987311
  · exact prime_11925869

theorem prime_49452581550719 : Nat.Prime 49452581550719 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (491,1), (17903,1), (2812883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_491
  · exact prime_17903
  · exact prime_2812883

theorem prime_3011347479614249131 : Nat.Prime 3011347479614249131 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,1), (5,1), (19,1), (59957,1), (88114244437,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_59957
  · exact prime_88114244437

theorem prime_19616871237013 : Nat.Prime 19616871237013 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (7,1), (1217,1), (21321481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_1217
  · exact prime_21321481

theorem prime_21240753265097 : Nat.Prime 21240753265097 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (2655094158137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2655094158137

theorem prime_12450751815271172041 : Nat.Prime 12450751815271172041 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,3), (5,1), (11,1), (131,1), (8000328870943,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_8000328870943

theorem prime_1337969 : Nat.Prime 1337969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (17,1), (4919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_4919

theorem prime_18093927039368350337 : Nat.Prime 18093927039368350337 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (41,1), (139,1), (554887,1), (44701249,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_554887
  · exact prime_44701249

theorem prime_797060382154241 : Nat.Prime 797060382154241 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (5,1), (113,1), (2755324883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_2755324883

theorem prime_19564699409833266851 : Nat.Prime 19564699409833266851 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,2), (7,2), (251,1), (577,1), (55138831819,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_251
  · exact OMA.CunninghamPrimes.prime_577
  · exact prime_55138831819

theorem prime_1154257183 : Nat.Prime 1154257183 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (13,1), (19,1), (86539,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_86539

theorem prime_25394524415842506913 : Nat.Prime 25394524415842506913 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,5), (13,1), (41,1), (6127123340939,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_6127123340939

theorem prime_204710635813423 : Nat.Prime 204710635813423 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (521,1), (6367,1), (10285291,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_521
  · exact prime_6367
  · exact prime_10285291

theorem prime_31347559232075126851 : Nat.Prime 31347559232075126851 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (37,1), (61,1), (18773,1), (4932274439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_61
  · exact prime_18773
  · exact prime_4932274439

theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (13,1), (73,1), (163,1), (209333,1), (31722973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_163
  · exact prime_209333
  · exact prime_31722973

theorem prime_2386147065182149 : Nat.Prime 2386147065182149 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (37717,1), (5272041487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_37717
  · exact prime_5272041487

theorem prime_96833299198971305921 : Nat.Prime 96833299198971305921 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (23,1), (29,1), (157,1), (569,1), (5078518021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_157
  · exact OMA.CunninghamPrimes.prime_569
  · exact prime_5078518021

theorem prime_168813603058115744761 : Nat.Prime 168813603058115744761 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (5,1), (229,1), (1205647,1), (5095309171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_1205647
  · exact prime_5095309171

theorem prime_194193974563158088483 : Nat.Prime 194193974563158088483 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (31,1), (359,1), (2908227372377843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_359
  · exact prime_2908227372377843

theorem prime_416115013830990336221 : Nat.Prime 416115013830990336221 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (179,1), (6257,1), (525697,1), (35336921,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_6257
  · exact prime_525697
  · exact prime_35336921

theorem prime_7100442359 : Nat.Prime 7100442359 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (3550221179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3550221179

theorem prime_518144156602508243009 : Nat.Prime 518144156602508243009 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (257,1), (797,1), (39525665051893,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_257
  · exact OMA.CunninghamPrimes.prime_797
  · exact prime_39525665051893

theorem prime_637996501286702584141 : Nat.Prime 637996501286702584141 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (317,1), (2357,1), (3137,1), (4536633373,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_317
  · exact prime_2357
  · exact prime_3137
  · exact prime_4536633373

theorem prime_6869636755322659 : Nat.Prime 6869636755322659 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,1), (3,1), (193,1), (709,1), (8367177439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_193
  · exact prime_709
  · exact prime_8367177439

theorem prime_2203942033439148343973 : Nat.Prime 2203942033439148343973 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (41,1), (157,1), (85596630163086389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_157
  · exact prime_85596630163086389

theorem prime_3211586054639813621611 : Nat.Prime 3211586054639813621611 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (3,3), (5,1), (7,1), (17,1), (19,1), (29,1), (131,1), (140111,1), (9883567,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_140111
  · exact prime_9883567

theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (71,1), (83,1), (151,1), (2607359,1), (15751691,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_151
  · exact prime_2607359
  · exact prime_15751691

theorem prime_4105902567209832582077 : Nat.Prime 4105902567209832582077 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (13,1), (19,1), (317,1), (13109690312806781,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_317
  · exact prime_13109690312806781

theorem prime_4635260015873357770993 : Nat.Prime 4635260015873357770993 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (101,1), (271,1), (6899,1), (170464833767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_271
  · exact prime_6899
  · exact prime_170464833767

theorem prime_41113485425223749 : Nat.Prime 41113485425223749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (37,1), (149,1), (1864388056649,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_149
  · exact prime_1864388056649

theorem prime_6319957642033539607139 : Nat.Prime 6319957642033539607139 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (17,1), (19,1), (1019,1), (1371542992308791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_1019
  · exact prime_1371542992308791

theorem prime_94606679 : Nat.Prime 94606679 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (47303339,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_47303339

theorem prime_25336594975374725568037 : Nat.Prime 25336594975374725568037 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (61,1), (233,1), (30544403,1), (694786811,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_233
  · exact prime_30544403
  · exact prime_694786811

theorem prime_36441674155824796521521 : Nat.Prime 36441674155824796521521 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (11,2), (13,2), (131,1), (170045429328301,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_170045429328301

theorem prime_34598597569057 : Nat.Prime 34598597569057 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (19,2), (332781217,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_332781217

theorem prime_948664404089150657 : Nat.Prime 948664404089150657 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (14822881313892979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_14822881313892979

theorem prime_17142571871 : Nat.Prime 17142571871 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (5,1), (2621,1), (654047,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_2621
  · exact prime_654047

theorem prime_179293953141823358107657 : Nat.Prime 179293953141823358107657 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (47,1), (449,1), (2567923,1), (15317422639,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_449
  · exact prime_2567923
  · exact prime_15317422639

theorem prime_258873118903673631167 : Nat.Prime 258873118903673631167 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (454907,1), (14975479597951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_454907
  · exact prime_14975479597951

theorem prime_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (13,1), (269,1), (32873221,1), (369054083513,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_269
  · exact prime_32873221
  · exact prime_369054083513

theorem prime_7578634517 : Nat.Prime 7578634517 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (67,1), (28278487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_67
  · exact prime_28278487

theorem prime_169046589102427 : Nat.Prime 169046589102427 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7,1), (37,1), (94747,1), (382709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_94747
  · exact prime_382709

theorem prime_119073079 : Nat.Prime 119073079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,4), (735019,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_735019

theorem prime_2220842644284984664160257 : Nat.Prime 2220842644284984664160257 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,11), (3,1), (73,1), (223,1), (5407,1), (4106600808733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_223
  · exact prime_5407
  · exact prime_4106600808733

theorem prime_4036962584010807014809213 : Nat.Prime 4036962584010807014809213 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (11,2), (19,1), (41,1), (71,1), (62189,1), (269437148327,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_62189
  · exact prime_269437148327

theorem prime_4195047948233 : Nat.Prime 4195047948233 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (523,1), (1002640523,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_523
  · exact prime_1002640523

theorem prime_410598520605907 : Nat.Prime 410598520605907 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (83,1), (193,1), (10531,1), (405659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_83
  · exact OMA.CunninghamPrimes.prime_193
  · exact prime_10531
  · exact prime_405659

theorem prime_11575709336636595278866333 : Nat.Prime 11575709336636595278866333 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (7,1), (179,1), (307,1), (835902580577269297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_179
  · exact OMA.CunninghamPrimes.prime_307
  · exact prime_835902580577269297

theorem prime_1008422267 : Nat.Prime 1008422267 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (504211133,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_504211133

theorem prime_40732698563 : Nat.Prime 40732698563 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (661,1), (1339627,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_661
  · exact prime_1339627

theorem prime_18208260781190156536114609 : Nat.Prime 18208260781190156536114609 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,4), (3,2), (17,2), (167,1), (2189599,1), (1196539590011,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_2189599
  · exact prime_1196539590011

theorem prime_116642459037781811 : Nat.Prime 116642459037781811 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,1), (1666320843396883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1666320843396883

theorem prime_6994716255602947 : Nat.Prime 6994716255602947 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (13,1), (269,1), (1871,1), (59392031,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_269
  · exact prime_1871
  · exact prime_59392031

theorem prime_14153276605813264303 : Nat.Prime 14153276605813264303 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2358879434302210717,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_2358879434302210717

theorem prime_1289819781460739 : Nat.Prime 1289819781460739 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,2), (41,1), (463,1), (280768783,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_463
  · exact prime_280768783

theorem prime_3909754398506227 : Nat.Prime 3909754398506227 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (109,1), (48023,1), (124486553,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_48023
  · exact prime_124486553

theorem prime_76736296157 : Nat.Prime 76736296157 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,2), (113515231,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_113515231

theorem prime_7304499479957 : Nat.Prime 7304499479957 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (141257,1), (1846811,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_141257
  · exact prime_1846811

theorem prime_3475782313453 : Nat.Prime 3475782313453 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (63737,1), (504937,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_63737
  · exact prime_504937

theorem prime_47529240749 : Nat.Prime 47529240749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (1080210017,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_1080210017

theorem prime_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (43,1), (383,1), (31393,1), (813402229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_383
  · exact prime_31393
  · exact prime_813402229

theorem prime_490112970341 : Nat.Prime 490112970341 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (7,1), (23,1), (152208997,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_152208997

theorem prime_5405369360996178738798259049 : Nat.Prime 5405369360996178738798259049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (787,1), (858540241581349863214463,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_787
  · exact prime_858540241581349863214463

theorem prime_4521439223243 : Nat.Prime 4521439223243 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (23,1), (98292157027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_98292157027

theorem prime_6975729612775483517844546731 : Nat.Prime 6975729612775483517844546731 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,1), (593,1), (1951249,1), (86124003836379527,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_593
  · exact prime_1951249
  · exact prime_86124003836379527

theorem prime_521024967913 : Nat.Prime 521024967913 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (113,1), (192118351,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_192118351

theorem prime_11514895455487400649824422273 : Nat.Prime 11514895455487400649824422273 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,7), (3,1), (31,1), (41,1), (61,1), (547,1), (1795847,1), (393728388727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_547
  · exact prime_1795847
  · exact prime_393728388727

theorem prime_13164564773 : Nat.Prime 13164564773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3291141193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3291141193

theorem prime_181359652883 : Nat.Prime 181359652883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (90679826441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_90679826441

theorem prime_14127931055539928777 : Nat.Prime 14127931055539928777 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (109,1), (1485277,1), (10908238529,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_1485277
  · exact prime_10908238529

theorem prime_1087439997583 : Nat.Prime 1087439997583 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (127,1), (919,1), (172541,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_127
  · exact prime_919
  · exact prime_172541

theorem prime_198361099 : Nat.Prime 198361099 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (13,1), (847697,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_847697

end OMA.TenPrimes
