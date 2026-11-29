import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3
import PrimeLevel0Part4
import PrimeLevel0Part5

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_41771 : Nat.Prime 41771 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (4177,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_4177

theorem prime_231388057 : Nat.Prime 231388057 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (1071241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1071241

theorem prime_7927 : Nat.Prime 7927 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1321

theorem prime_3466471 : Nat.Prime 3466471 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (17,1), (971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_971

theorem prime_42994320196759 : Nat.Prime 42994320196759 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (7,1), (149,1), (6870297251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_149
  · exact prime_6870297251

theorem prime_22465747 : Nat.Prime 22465747 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (53,1), (23549,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_23549

theorem prime_327023 : Nat.Prime 327023 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (113,1), (1447,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_1447

theorem prime_2567923 : Nat.Prime 2567923 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (61141,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_61141

theorem prime_52100077 : Nat.Prime 52100077 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (620239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_620239

theorem prime_311913891395372333 : Nat.Prime 311913891395372333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (317,1), (5471,1), (6571,1), (622049,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_317
  · exact prime_5471
  · exact prime_6571
  · exact prime_622049

theorem prime_227453 : Nat.Prime 227453 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (101,1), (563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_563

theorem prime_11779 : Nat.Prime 11779 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (13,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_151

theorem prime_32873221 : Nat.Prime 32873221 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,1), (181,1), (1009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_1009

theorem prime_4220269 : Nat.Prime 4220269 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,2), (3,1), (13,2), (2081,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_2081

theorem prime_33413 : Nat.Prime 33413 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (8353,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_8353

theorem prime_1571027 : Nat.Prime 1571027 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (53,1), (14821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_14821

theorem prime_17657 : Nat.Prime 17657 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (2207,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2207

theorem prime_15791 : Nat.Prime 15791 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,1), (5,1), (1579,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1579

theorem prime_28046273581 : Nat.Prime 28046273581 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (5,1), (13,1), (307,1), (39041,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_307
  · exact prime_39041

theorem prime_1437003767 : Nat.Prime 1437003767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (29,1), (179,1), (12583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_12583

theorem prime_92216851 : Nat.Prime 92216851 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (11,1), (55889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_55889

theorem prime_62189 : Nat.Prime 62189 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (2221,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_2221

theorem prime_14639 : Nat.Prime 14639 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (13,1), (563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_563

theorem prime_53993112525601 : Nat.Prime 53993112525601 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,5), (3,1), (5,2), (29,1), (71,1), (10926241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_10926241

theorem prime_91870409 : Nat.Prime 91870409 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (37,1), (101,1), (439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_439

theorem prime_374399 : Nat.Prime 374399 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (131,1), (1429,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_1429

theorem prime_18439 : Nat.Prime 18439 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_439

theorem prime_4339613 : Nat.Prime 4339613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (137,1), (7919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_7919

theorem prime_44098319 : Nat.Prime 44098319 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (11,1), (1201,1), (1669,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_1201
  · exact prime_1669

theorem prime_3014941 : Nat.Prime 3014941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (109,1), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_461

theorem prime_6634357 : Nat.Prime 6634357 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (83,1), (6661,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_6661

theorem prime_7699 : Nat.Prime 7699 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1283

theorem prime_2189599 : Nat.Prime 2189599 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (19,1), (19207,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_19207

theorem prime_119653959001 : Nat.Prime 119653959001 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,3), (131,1), (251,1), (1213,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_131
  · exact OMA.CunninghamPrimes.prime_251
  · exact prime_1213

theorem prime_175698362523421 : Nat.Prime 175698362523421 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (5,1), (11,1), (479,1), (185253751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_479
  · exact prime_185253751

theorem prime_95012022089 : Nat.Prime 95012022089 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (167,2), (257,1), (1657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_167
  · exact OMA.CunninghamPrimes.prime_257
  · exact prime_1657

theorem prime_210011 : Nat.Prime 210011 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (21001,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_21001

theorem prime_241049 : Nat.Prime 241049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (29,1), (1039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_1039

theorem prime_6684971 : Nat.Prime 6684971 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (109,1), (6133,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_6133

theorem prime_48023 : Nat.Prime 48023 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (13,1), (1847,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_1847

theorem prime_29753 : Nat.Prime 29753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (3719,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3719

theorem prime_10691 : Nat.Prime 10691 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (1069,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1069

theorem prime_35363 : Nat.Prime 35363 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17681,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_17681

theorem prime_1846811 : Nat.Prime 1846811 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,2), (3769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_3769

theorem prime_7013 : Nat.Prime 7013 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1753

theorem prime_294479 : Nat.Prime 294479 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (113,1), (1303,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_1303

theorem prime_33756563 : Nat.Prime 33756563 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (311,1), (7753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_311
  · exact prime_7753

theorem prime_1831987 : Nat.Prime 1831987 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (13,1), (7829,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_7829

theorem prime_12684083 : Nat.Prime 12684083 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (79,1), (80279,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_80279

theorem prime_25620303658769977 : Nat.Prime 25620303658769977 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (13,1), (19,1), (43,1), (4421,1), (22734589,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_4421
  · exact prime_22734589

theorem prime_6343 : Nat.Prime 6343 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_151

theorem prime_4897927 : Nat.Prime 4897927 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (11,1), (29,1), (853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_853

theorem prime_3128212463 : Nat.Prime 3128212463 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (29303,1), (53377,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_29303
  · exact prime_53377

theorem prime_1316989 : Nat.Prime 1316989 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (36583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_36583

theorem prime_1117889 : Nat.Prime 1117889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (17467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_17467

theorem prime_8573519 : Nat.Prime 8573519 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (829,1), (5171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_829
  · exact prime_5171

theorem prime_1280789 : Nat.Prime 1280789 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (97,1), (3301,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_3301

theorem prime_65621398121 : Nat.Prime 65621398121 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (47,1), (89,1), (173,1), (2267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_173
  · exact prime_2267

theorem prime_379133 : Nat.Prime 379133 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,1), (23,1), (317,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_317

theorem prime_112087 : Nat.Prime 112087 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (13,1), (479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_479

theorem prime_137130883 : Nat.Prime 137130883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (3265021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_3265021

theorem prime_1843631 : Nat.Prime 1843631 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (263,1), (701,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_701

theorem prime_36319 : Nat.Prime 36319 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (6053,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_6053

theorem prime_1485277 : Nat.Prime 1485277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (13,1), (9521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_9521

theorem prime_527179 : Nat.Prime 527179 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (41,1), (2143,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_2143

theorem prime_8627 : Nat.Prime 8627 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (19,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_227

theorem prime_50333 : Nat.Prime 50333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (12583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_12583

theorem prime_52981 : Nat.Prime 52981 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_883

theorem prime_3391520609 : Nat.Prime 3391520609 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (15140717,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_15140717

theorem prime_364759 : Nat.Prime 364759 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (60793,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_60793

theorem prime_2837 : Nat.Prime 2837 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_709

theorem prime_68521 : Nat.Prime 68521 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_571

theorem prime_3813571 : Nat.Prime 3813571 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (42373,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_42373

theorem prime_124783 : Nat.Prime 124783 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (2971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_2971

theorem prime_6568973 : Nat.Prime 6568973 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1642243,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1642243

theorem prime_34759 : Nat.Prime 34759 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (1931,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1931

theorem prime_3323 : Nat.Prime 3323 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_151

theorem prime_16306547 : Nat.Prime 16306547 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (43,1), (127,1), (1493,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_127
  · exact prime_1493

theorem prime_213043 : Nat.Prime 213043 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (35507,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_35507

theorem prime_2318449867 : Nat.Prime 2318449867 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (103,1), (599,1), (6263,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_103
  · exact OMA.CunninghamPrimes.prime_599
  · exact prime_6263

theorem prime_2002267 : Nat.Prime 2002267 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,3), (7,1), (5297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_5297

theorem prime_14207 : Nat.Prime 14207 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_7103

theorem prime_6276733 : Nat.Prime 6276733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (11,1), (6793,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_6793

theorem prime_51473 : Nat.Prime 51473 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (3217,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3217

theorem prime_40862113 : Nat.Prime 40862113 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,5), (3,1), (499,1), (853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_499
  · exact prime_853

theorem prime_106675511 : Nat.Prime 106675511 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,1), (17,1), (587,1), (1069,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_587
  · exact prime_1069

theorem prime_191459 : Nat.Prime 191459 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (29,1), (3301,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_3301

theorem prime_4605409 : Nat.Prime 4605409 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,5), (3,2), (15991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_15991

theorem prime_5921561 : Nat.Prime 5921561 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (317,1), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_317
  · exact prime_467

theorem prime_10991797 : Nat.Prime 10991797 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (47,1), (19489,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_19489

theorem prime_688333 : Nat.Prime 688333 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (19,1), (3019,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_3019

theorem prime_104228587 : Nat.Prime 104228587 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (7,2), (11,1), (3581,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_3581

theorem prime_557272741 : Nat.Prime 557272741 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (31,1), (53,1), (5653,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_5653

theorem prime_28697803 : Nat.Prime 28697803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (17,1), (40193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_40193

theorem prime_85180957 : Nat.Prime 85180957 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (37,1), (27407,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_27407

theorem prime_38821 : Nat.Prime 38821 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (647,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_647

theorem prime_1448184834215099 : Nat.Prime 1448184834215099 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,3), (89,1), (349,1), (67964863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_349
  · exact prime_67964863

theorem prime_6561857 : Nat.Prime 6561857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,1), (97,1), (151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_151

theorem prime_4605893 : Nat.Prime 4605893 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1151473,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1151473

theorem prime_243121 : Nat.Prime 243121 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,4), (3,1), (5,1), (1013,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1013

theorem prime_431833 : Nat.Prime 431833 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (19,1), (947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_947

theorem prime_2990749 : Nat.Prime 2990749 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (249229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_249229

theorem prime_32141 : Nat.Prime 32141 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (1607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1607

theorem prime_378533 : Nat.Prime 378533 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (11,1), (1229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_1229

theorem prime_20345907364240363 : Nat.Prime 20345907364240363 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (619,1), (1933,1), (2834022601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_619
  · exact prime_1933
  · exact prime_2834022601

theorem prime_361223 : Nat.Prime 361223 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (179,1), (1009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_1009

theorem prime_1574029 : Nat.Prime 1574029 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (23,1), (1901,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_1901

theorem prime_6779 : Nat.Prime 6779 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3389

theorem prime_24971 : Nat.Prime 24971 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (11,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_227

theorem prime_269327 : Nat.Prime 269327 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (311,1), (433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_311
  · exact OMA.CunninghamPrimes.prime_433

theorem prime_14107 : Nat.Prime 14107 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (2351,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_2351

theorem prime_182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,79), (5,1), (13,2), (53,1), (157,1), (313,1), (1249,1), (1613,1), (3121,1), (21841,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_53
  · exact OMA.CunninghamPrimes.prime_157
  · exact OMA.CunninghamPrimes.prime_313
  · exact prime_1249
  · exact OMA.CunninghamPrimes.prime_1613
  · exact prime_3121
  · exact prime_21841

theorem prime_8963 : Nat.Prime 8963 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (4481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_4481

theorem prime_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,4), (3,1), (5,1), (23,1), (89,1), (257,1), (353,1), (397,1), (683,1), (2113,1), (65537,1), (229153,1), (5304641,1), (119782433,1), (2931542417,1), (43872038849,1), (275509565477848842604777623828011666349761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_257
  · exact OMA.CunninghamPrimes.prime_353
  · exact OMA.CunninghamPrimes.prime_397
  · exact OMA.CunninghamPrimes.prime_683
  · exact OMA.CunninghamPrimes.prime_2113
  · exact OMA.CunninghamPrimes.prime_65537
  · exact prime_229153
  · exact prime_5304641
  · exact OMA.CunninghamPrimes.prime_119782433
  · exact OMA.CunninghamPrimes.prime_2931542417
  · exact OMA.CunninghamPrimes.prime_43872038849
  · exact OMA.CunninghamPrimes.prime_275509565477848842604777623828011666349761

end OMA.TenPrimes
