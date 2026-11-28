import Pratt

namespace OMA.CunninghamPrimes

theorem prime_2 : Nat.Prime 2 := by decide +kernel

theorem prime_3 : Nat.Prime 3 := by decide +kernel

theorem prime_7 : Nat.Prime 7 := by decide +kernel

theorem prime_41 : Nat.Prime 41 := by decide +kernel

theorem prime_73 : Nat.Prime 73 := by decide +kernel

theorem prime_293 : Nat.Prime 293 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_73

theorem prime_3517 : Nat.Prime 3517 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_293

theorem prime_12112549 : Nat.Prime 12112549 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (7,1), (41,1), (3517,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_3517

theorem prime_83 : Nat.Prime 83 := by decide +kernel

theorem prime_13 : Nat.Prime 13 := by decide +kernel

theorem prime_1093 : Nat.Prime 1093 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

theorem prime_13063537 : Nat.Prime 13063537 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (83,1), (1093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_1093

theorem prime_67 : Nat.Prime 67 := by decide +kernel

theorem prime_197 : Nat.Prime 197 := by decide +kernel

theorem prime_15152453 : Nat.Prime 15152453 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (7,1), (41,1), (67,1), (197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_41
  · exact prime_67
  · exact prime_197

theorem prime_53 : Nat.Prime 53 := by decide +kernel

theorem prime_251 : Nat.Prime 251 := by decide +kernel

theorem prime_503 : Nat.Prime 503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_251

theorem prime_6037 : Nat.Prime 6037 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_503

theorem prime_15358129 : Nat.Prime 15358129 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (53,1), (6037,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_6037

theorem prime_5 : Nat.Prime 5 := by decide +kernel

theorem prime_241 : Nat.Prime 241 := by decide +kernel

theorem prime_15790321 : Nat.Prime 15790321 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,2), (5,1), (7,1), (13,1), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_241

theorem prime_103 : Nat.Prime 103 := by decide +kernel

theorem prime_107 : Nat.Prime 107 := by decide +kernel

theorem prime_131 : Nat.Prime 131 := by decide +kernel

theorem prime_17325013 : Nat.Prime 17325013 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (103,1), (107,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103
  · exact prime_107
  · exact prime_131

theorem prime_47 : Nat.Prime 47 := by decide +kernel

theorem prime_137 : Nat.Prime 137 := by decide +kernel

theorem prime_115903 : Nat.Prime 115903 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (47,1), (137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_137

theorem prime_22253377 : Nat.Prime 22253377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (115903,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_115903

theorem prime_1951 : Nat.Prime 1951 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

theorem prime_42875177 : Nat.Prime 42875177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (41,1), (67,1), (1951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_67
  · exact prime_1951

theorem prime_31 : Nat.Prime 31 := by decide +kernel

theorem prime_181 : Nat.Prime 181 := by decide +kernel

theorem prime_43249589 : Nat.Prime 43249589 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (41,1), (47,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_41
  · exact prime_47
  · exact prime_181

theorem prime_29 : Nat.Prime 29 := by decide +kernel

theorem prime_113 : Nat.Prime 113 := by decide +kernel

theorem prime_8191 : Nat.Prime 8191 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (3,2), (5,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13

theorem prime_107367629 : Nat.Prime 107367629 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (29,1), (113,1), (8191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_113
  · exact prime_8191

theorem prime_11 : Nat.Prime 11 := by decide +kernel

theorem prime_173 : Nat.Prime 173 := by decide +kernel

theorem prime_281 : Nat.Prime 281 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_119782433 : Nat.Prime 119782433 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (11,1), (173,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_173
  · exact prime_281

theorem prime_61 : Nat.Prime 61 := by decide +kernel

theorem prime_71 : Nat.Prime 71 := by decide +kernel

theorem prime_17 : Nat.Prime 17 := by decide +kernel

theorem prime_953 : Nat.Prime 953 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

theorem prime_148587949 : Nat.Prime 148587949 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (61,1), (71,1), (953,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_71
  · exact prime_953

theorem prime_19 : Nat.Prime 19 := by decide +kernel

theorem prime_283 : Nat.Prime 283 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47

theorem prime_183076097 : Nat.Prime 183076097 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (7,1), (19,2), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_283

theorem prime_37 : Nat.Prime 37 := by decide +kernel

theorem prime_139 : Nat.Prime 139 := by decide +kernel

theorem prime_2503 : Nat.Prime 2503 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_139

theorem prime_184481113 : Nat.Prime 184481113 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,1), (37,1), (83,1), (2503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_83
  · exact prime_2503

theorem prime_231769777 : Nat.Prime 231769777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (7,1), (37,1), (103,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_103
  · exact prime_181

theorem prime_1237 : Nat.Prime 1237 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_49481 : Nat.Prime 49481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (1237,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1237

theorem prime_308761441 : Nat.Prime 308761441 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,5), (3,1), (5,1), (13,1), (49481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_49481

theorem prime_1973 : Nat.Prime 1973 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29

theorem prime_3947 : Nat.Prime 3947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1973

theorem prime_78941 : Nat.Prime 78941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (3947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3947

theorem prime_631529 : Nat.Prime 631529 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (78941,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_78941

theorem prime_520379897 : Nat.Prime 520379897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (103,1), (631529,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_631529

theorem prime_536903681 : Nat.Prime 536903681 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,15), (5,1), (29,1), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_113

theorem prime_191 : Nat.Prime 191 := by decide +kernel

theorem prime_3821 : Nat.Prime 3821 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_191

theorem prime_586477649 : Nat.Prime 586477649 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (53,1), (181,1), (3821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_181
  · exact prime_3821

theorem prime_109 : Nat.Prime 109 := by decide +kernel

theorem prime_23 : Nat.Prime 23 := by decide +kernel

theorem prime_5659 : Nat.Prime 5659 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (23,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_41

theorem prime_101863 : Nat.Prime 101863 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5659

theorem prime_666184021 : Nat.Prime 666184021 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (5,1), (109,1), (101863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_109
  · exact prime_101863

theorem prime_1459 : Nat.Prime 1459 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,6)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_1198107457 : Nat.Prime 1198107457 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (7,1), (13,1), (47,1), (1459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_47
  · exact prime_1459

theorem prime_4057 : Nat.Prime 4057 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (13,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

theorem prime_1692645313 : Nat.Prime 1692645313 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,1), (41,1), (53,1), (4057,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_53
  · exact prime_4057

theorem prime_349 : Nat.Prime 349 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

theorem prime_83761 : Nat.Prime 83761 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (5,1), (349,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_349

theorem prime_2559066073 : Nat.Prime 2559066073 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,1), (19,1), (67,1), (83761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_67
  · exact prime_83761

theorem prime_239 : Nat.Prime 239 := by decide +kernel

theorem prime_1913 : Nat.Prime 1913 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_239

theorem prime_1451 : Nat.Prime 1451 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29

theorem prime_8707 : Nat.Prime 8707 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (1451,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1451

theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (11,1), (1913,1), (8707,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1913
  · exact prime_8707

theorem prime_683 : Nat.Prime 683 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31

theorem prime_1367 : Nat.Prime 1367 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (683,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_683

theorem prime_10937 : Nat.Prime 10937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1367

theorem prime_3770202641 : Nat.Prime 3770202641 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (5,1), (31,1), (139,1), (10937,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_139
  · exact prime_10937

theorem prime_43 : Nat.Prime 43 := by decide +kernel

theorem prime_3511 : Nat.Prime 3511 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,3), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

theorem prime_266837 : Nat.Prime 266837 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (3511,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_3511

theorem prime_3855260977 : Nat.Prime 3855260977 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (7,1), (43,1), (266837,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_266837

theorem prime_65537 : Nat.Prime 65537 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,16)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact prime_2

theorem prime_4278255361 : Nat.Prime 4278255361 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,8), (3,1), (5,1), (17,1), (65537,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_65537

theorem prime_229 : Nat.Prime 229 := by decide +kernel

theorem prime_257 : Nat.Prime 257 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl
  · exact prime_2

theorem prime_4562284561 : Nat.Prime 4562284561 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (5,1), (17,1), (19,1), (229,1), (257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_19
  · exact prime_229
  · exact prime_257

theorem prime_499 : Nat.Prime 499 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83

theorem prime_569 : Nat.Prime 569 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_71

theorem prime_567863 : Nat.Prime 567863 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (499,1), (569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_499
  · exact prime_569

theorem prime_4999465853 : Nat.Prime 4999465853 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (71,1), (567863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_71
  · exact prime_567863

theorem prime_192817 : Nat.Prime 192817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (13,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_103

theorem prime_5585522857 : Nat.Prime 5585522857 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (17,1), (71,1), (192817,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_71
  · exact prime_192817

theorem prime_5861 : Nat.Prime 5861 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_293

theorem prime_46889 : Nat.Prime 46889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5861,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5861

theorem prime_7484047069 : Nat.Prime 7484047069 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (47,1), (283,1), (46889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_283
  · exact prime_46889

theorem prime_79 : Nat.Prime 79 := by decide +kernel

theorem prime_1721 : Nat.Prime 1721 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43

theorem prime_271919 : Nat.Prime 271919 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (79,1), (1721,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_1721

theorem prime_2175353 : Nat.Prime 2175353 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (271919,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_271919

theorem prime_4350707 : Nat.Prime 4350707 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (2175353,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2175353

theorem prime_8562191377 : Nat.Prime 8562191377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (41,1), (4350707,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_4350707

theorem prime_101 : Nat.Prime 101 := by decide +kernel

theorem prime_1067851 : Nat.Prime 1067851 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (5,2), (7,1), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_113

theorem prime_23492723 : Nat.Prime 23492723 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (1067851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1067851

theorem prime_9491060093 : Nat.Prime 9491060093 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (101,1), (23492723,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_23492723

theorem prime_281651 : Nat.Prime 281651 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,2), (43,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_131

theorem prime_19707683773 : Nat.Prime 19707683773 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,3), (17,1), (281651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_281651

theorem prime_1091 : Nat.Prime 1091 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_109

theorem prime_23592342593 : Nat.Prime 23592342593 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,1), (13,1), (47,1), (79,1), (1091,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_47
  · exact prime_79
  · exact prime_1091

theorem prime_1217 : Nat.Prime 1217 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_19

theorem prime_37831175201 : Nat.Prime 37831175201 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,2), (7,2), (13,1), (61,1), (1217,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_61
  · exact prime_1217

theorem prime_97 : Nat.Prime 97 := by decide +kernel

theorem prime_3299941 : Nat.Prime 3299941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,5), (5,1), (7,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_97

theorem prime_43717618369 : Nat.Prime 43717618369 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,2), (23,1), (3299941,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_3299941

theorem prime_307 : Nat.Prime 307 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_4951 : Nat.Prime 4951 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

theorem prime_43872038849 : Nat.Prime 43872038849 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (11,1), (41,1), (307,1), (4951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_41
  · exact prime_307
  · exact prime_4951

theorem prime_1054267 : Nat.Prime 1054267 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (29,1), (73,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_73
  · exact prime_83

theorem prime_69581623 : Nat.Prime 69581623 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (11,1), (1054267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1054267

theorem prime_46202197673 : Nat.Prime 46202197673 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (83,1), (69581623,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_69581623

theorem prime_149 : Nat.Prime 149 := by decide +kernel

theorem prime_443 : Nat.Prime 443 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17

theorem prime_660071 : Nat.Prime 660071 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (149,1), (443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_149
  · exact prime_443

theorem prime_242906129 : Nat.Prime 242906129 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (23,1), (660071,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_660071

theorem prime_54410972897 : Nat.Prime 54410972897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (242906129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_242906129

theorem prime_491 : Nat.Prime 491 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_983 : Nat.Prime 983 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (491,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_491

theorem prime_790333 : Nat.Prime 790333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (67,1), (983,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_983

theorem prime_88959882481 : Nat.Prime 88959882481 := by
  apply OMA.Pratt.verify (g := 26) (fs := [(2,4), (3,1), (5,1), (7,1), (67,1), (790333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_67
  · exact prime_790333

theorem prime_1327 : Nat.Prime 1327 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (13,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17

theorem prime_5309 : Nat.Prime 5309 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1327,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1327

theorem prime_209957719973 : Nat.Prime 209957719973 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,2), (7,2), (11,1), (13,1), (17,1), (83,1), (5309,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_17
  · exact prime_83
  · exact prime_5309

theorem prime_12973 : Nat.Prime 12973 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,2), (3,1), (23,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_47

theorem prime_38767 : Nat.Prime 38767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (7,1), (13,1), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_71

theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (61,1), (12973,1), (38767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_12973
  · exact prime_38767

theorem prime_733 : Nat.Prime 733 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

theorem prime_472287102421 : Nat.Prime 472287102421 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (5,1), (7,1), (17,1), (31,1), (41,1), (71,1), (733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_31
  · exact prime_41
  · exact prime_71
  · exact prime_733

theorem prime_28751 : Nat.Prime 28751 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,1), (5,4), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23

theorem prime_487824887233 : Nat.Prime 487824887233 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,5), (1091,1), (28751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1091
  · exact prime_28751

theorem prime_1049 : Nat.Prime 1049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_131

theorem prime_3461 : Nat.Prime 3461 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_173

theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (61,1), (251,1), (1049,1), (3461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_251
  · exact prime_1049
  · exact prime_3461

theorem prime_5419 : Nat.Prime 5419 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43

theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,3), (5,1), (11,1), (31,1), (41,1), (43,1), (5419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_31
  · exact prime_41
  · exact prime_43
  · exact prime_5419

theorem prime_2437 : Nat.Prime 2437 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29

theorem prime_7321 : Nat.Prime 7321 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61

theorem prime_2368179743873 : Nat.Prime 2368179743873 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (17,1), (61,1), (2437,1), (7321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_61
  · exact prime_2437
  · exact prime_7321

theorem prime_89 : Nat.Prime 89 := by decide +kernel

theorem prime_271 : Nat.Prime 271 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_1205951 : Nat.Prime 1205951 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,2), (89,1), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_89
  · exact prime_271

theorem prime_2879347902817 : Nat.Prime 2879347902817 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,5), (3,1), (7,1), (11,1), (17,1), (19,1), (1205951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_17
  · exact prime_19
  · exact prime_1205951

theorem prime_127 : Nat.Prime 127 := by decide +kernel

theorem prime_337 : Nat.Prime 337 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,4), (3,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_148471 : Nat.Prime 148471 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,2), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_101

theorem prime_4981857697937 : Nat.Prime 4981857697937 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (7,2), (127,1), (337,1), (148471,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_127
  · exact prime_337
  · exact prime_148471

theorem prime_59 : Nat.Prime 59 := by decide +kernel

theorem prime_827 : Nat.Prime 827 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_59

theorem prime_4001 : Nat.Prime 4001 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5

theorem prime_13235309 : Nat.Prime 13235309 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (827,1), (4001,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_827
  · exact prime_4001

theorem prime_5218735279937 : Nat.Prime 5218735279937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (61,1), (101,1), (13235309,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_101
  · exact prime_13235309

theorem prime_769 : Nat.Prime 769 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,8), (3,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_36913 : Nat.Prime 36913 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_769

theorem prime_248055361 : Nat.Prime 248055361 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (3,1), (5,1), (7,1), (36913,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_36913

theorem prime_8174912477117 : Nat.Prime 8174912477117 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (11,1), (107,1), (248055361,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_107
  · exact prime_248055361

theorem prime_2371 : Nat.Prime 2371 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_79

theorem prime_5303 : Nat.Prime 5303 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_241

theorem prime_10607 : Nat.Prime 10607 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (5303,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5303

theorem prime_9739278030221 : Nat.Prime 9739278030221 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (17,2), (67,1), (2371,1), (10607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_67
  · exact prime_2371
  · exact prime_10607

theorem prime_199 : Nat.Prime 199 := by decide +kernel

theorem prime_41231 : Nat.Prime 41231 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (7,1), (19,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_31

theorem prime_23528569104401 : Nat.Prime 23528569104401 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,2), (67,1), (107,1), (199,1), (41231,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_67
  · exact prime_107
  · exact prime_199
  · exact prime_41231

theorem prime_577 : Nat.Prime 577 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_2309 : Nat.Prime 2309 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (577,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_577

theorem prime_1861 : Nat.Prime 1861 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

theorem prime_85607 : Nat.Prime 85607 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (23,1), (1861,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_1861

theorem prime_684857 : Nat.Prime 684857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (85607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_85607

theorem prime_24517014940753 : Nat.Prime 24517014940753 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,4), (3,1), (17,1), (19,1), (2309,1), (684857,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_2309
  · exact prime_684857

theorem prime_179 : Nat.Prime 179 := by decide +kernel

theorem prime_17029 : Nat.Prime 17029 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,2), (11,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_43

theorem prime_6096383 : Nat.Prime 6096383 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (179,1), (17029,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_179
  · exact prime_17029

theorem prime_44479210368001 : Nat.Prime 44479210368001 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,10), (3,1), (5,3), (19,1), (6096383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_6096383

theorem prime_373 : Nat.Prime 373 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31

theorem prime_347 : Nat.Prime 347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_173

theorem prime_16657 : Nat.Prime 16657 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_347

theorem prime_166571 : Nat.Prime 166571 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (16657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_16657

theorem prime_2998279 : Nat.Prime 2998279 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (166571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_166571

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (5,1), (47,1), (373,1), (2998279,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47
  · exact prime_373
  · exact prime_2998279

theorem prime_463 : Nat.Prime 463 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

theorem prime_929 : Nat.Prime 929 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_29

theorem prime_7433 : Nat.Prime 7433 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (929,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_929

theorem prime_74323515777853 : Nat.Prime 74323515777853 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (11,1), (19,1), (79,1), (109,1), (463,1), (7433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_79
  · exact prime_109
  · exact prime_463
  · exact prime_7433

theorem prime_178481 : Nat.Prime 178481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (23,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_97

theorem prime_140737471578113 : Nat.Prime 140737471578113 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,24), (47,1), (178481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_178481

theorem prime_619 : Nat.Prime 619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_1831 : Nat.Prime 1831 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61

theorem prime_347891 : Nat.Prime 347891 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (19,1), (1831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_1831

theorem prime_333808138537249 : Nat.Prime 333808138537249 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (67,1), (241,1), (619,1), (347891,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_241
  · exact prime_619
  · exact prime_347891

theorem prime_1423 : Nat.Prime 1423 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79

theorem prime_5693 : Nat.Prime 5693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1423

theorem prime_74713 : Nat.Prime 74713 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (11,1), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_283

theorem prime_358429848460993 : Nat.Prime 358429848460993 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,6), (3,2), (7,1), (11,1), (19,1), (5693,1), (74713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_19
  · exact prime_5693
  · exact prime_74713

theorem prime_1181 : Nat.Prime 1181 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (5,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_59

theorem prime_127549 : Nat.Prime 127549 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (1181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1181

theorem prime_53951 : Nat.Prime 53951 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,2), (13,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_83

theorem prime_107903 : Nat.Prime 107903 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (53951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_53951

theorem prime_5826763 : Nat.Prime 5826763 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (107903,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107903

theorem prime_600503817460697 : Nat.Prime 600503817460697 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (101,1), (127549,1), (5826763,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_127549
  · exact prime_5826763

theorem prime_109097 : Nat.Prime 109097 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (1049,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1049

theorem prime_2621 : Nat.Prime 2621 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_131

theorem prime_15727 : Nat.Prime 15727 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2621,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2621

theorem prime_649301712182209 : Nat.Prime 649301712182209 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (3,4), (73,1), (15727,1), (109097,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_15727
  · exact prime_109097

theorem prime_157 : Nat.Prime 157 := by decide +kernel

theorem prime_359 : Nat.Prime 359 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_179

theorem prime_719 : Nat.Prime 719 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (359,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_359

theorem prime_2791 : Nat.Prime 2791 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

theorem prime_16747 : Nat.Prime 16747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (2791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2791

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,6), (5,1), (719,1), (16747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_719
  · exact prime_16747

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,11), (157,1), (3853149761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_157
  · exact prime_3853149761

theorem prime_601 : Nat.Prime 601 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_1613 : Nat.Prime 1613 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (13,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31

theorem prime_1801 : Nat.Prime 1801 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,2), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_1801439824104653 : Nat.Prime 1801439824104653 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (31,1), (53,1), (157,1), (601,1), (1613,1), (1801,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_53
  · exact prime_157
  · exact prime_601
  · exact prime_1613
  · exact prime_1801

theorem prime_9623401 : Nat.Prime 9623401 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (5,2), (43,1), (373,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_373

theorem prime_1481 : Nat.Prime 1481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37

theorem prime_8887 : Nat.Prime 8887 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1481

theorem prime_622091 : Nat.Prime 622091 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,1), (8887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_8887

theorem prime_4501946625921233 : Nat.Prime 4501946625921233 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (47,1), (622091,1), (9623401,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_622091
  · exact prime_9623401

theorem prime_449 : Nat.Prime 449 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7

theorem prime_823 : Nat.Prime 823 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137

theorem prime_52673 : Nat.Prime 52673 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_823

theorem prime_1896229 : Nat.Prime 1896229 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (52673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_52673

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,3), (181,1), (1896229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_181
  · exact prime_1896229

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (449,1), (18533742247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_449
  · exact prime_18533742247

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (116503103764643,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_116503103764643

theorem prime_7237 : Nat.Prime 7237 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67

theorem prime_130267 : Nat.Prime 130267 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7237,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7237

theorem prime_389 : Nat.Prime 389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_97

theorem prime_2234417 : Nat.Prime 2234417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (359,1), (389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_359
  · exact prime_389

theorem prime_17875337 : Nat.Prime 17875337 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (2234417,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2234417

theorem prime_46571330499581 : Nat.Prime 46571330499581 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (130267,1), (17875337,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_130267
  · exact prime_17875337

theorem prime_64082150767423457 : Nat.Prime 64082150767423457 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (43,1), (46571330499581,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_46571330499581

theorem prime_1163 : Nat.Prime 1163 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_83

theorem prime_193 : Nat.Prime 193 := by decide +kernel

theorem prime_773 : Nat.Prime 773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_193

theorem prime_4639 : Nat.Prime 4639 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_773

theorem prime_431612561 : Nat.Prime 431612561 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (5,1), (1163,1), (4639,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1163
  · exact prime_4639

theorem prime_863225123 : Nat.Prime 863225123 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (431612561,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_431612561

theorem prime_69394460463940481 : Nat.Prime 69394460463940481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (11,1), (19,1), (601,1), (863225123,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_601
  · exact prime_863225123

theorem prime_421 : Nat.Prime 421 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_4211 : Nat.Prime 4211 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_421

theorem prime_16412467 : Nat.Prime 16412467 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (19,1), (131,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_131
  · exact prime_157

theorem prime_148067197374074653 : Nat.Prime 148067197374074653 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,3), (83,1), (239,1), (4211,1), (16412467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_239
  · exact prime_4211
  · exact prime_16412467

theorem prime_2801 : Nat.Prime 2801 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_3851 : Nat.Prime 3851 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11

theorem prime_7703 : Nat.Prime 7703 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3851

theorem prime_107843 : Nat.Prime 107843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (7703,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7703

theorem prime_215687 : Nat.Prime 215687 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (107843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_107843

theorem prime_1725497 : Nat.Prime 1725497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (215687,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_215687

theorem prime_5364759977671 : Nat.Prime 5364759977671 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (5,1), (37,1), (2801,1), (1725497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_2801
  · exact prime_1725497

theorem prime_473000157711296729 : Nat.Prime 473000157711296729 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (103,1), (107,1), (5364759977671,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_107
  · exact prime_5364759977671

theorem prime_3388727 : Nat.Prime 3388727 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,3), (19,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19
  · exact prime_67

theorem prime_2789747 : Nat.Prime 2789747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (67,1), (109,1), (191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_109
  · exact prime_191

theorem prime_549675408461419937 : Nat.Prime 549675408461419937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (23,1), (79,1), (2789747,1), (3388727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_79
  · exact prime_2789747
  · exact prime_3388727

theorem prime_211 : Nat.Prime 211 := by decide +kernel

theorem prime_223 : Nat.Prime 223 := by decide +kernel

theorem prime_51521 : Nat.Prime 51521 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (7,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_23

theorem prime_46531191151 : Nat.Prime 46531191151 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,4), (5,2), (223,1), (51521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_223
  · exact prime_51521

theorem prime_4746181497403 : Nat.Prime 4746181497403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (46531191151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_46531191151

theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (109,1), (211,1), (4746181497403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_109
  · exact prime_211
  · exact prime_4746181497403

theorem prime_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,32), (3,1), (5,1), (17,1), (257,1), (65537,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_257
  · exact prime_65537

theorem prime_2347 : Nat.Prime 2347 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_23

theorem prime_6679 : Nat.Prime 6679 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (7,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_53

theorem prime_26717 : Nat.Prime 26717 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (6679,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_6679

theorem prime_277 : Nat.Prime 277 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

theorem prime_9973 : Nat.Prime 9973 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (3,2), (277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_277

theorem prime_1416167 : Nat.Prime 1416167 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (71,1), (9973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_9973

theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,3), (7,1), (73,1), (2347,1), (26717,1), (1416167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_73
  · exact prime_2347
  · exact prime_26717
  · exact prime_1416167

theorem prime_379 : Nat.Prime 379 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_839323 : Nat.Prime 839323 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5), (11,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_157

theorem prime_10772254113289 : Nat.Prime 10772254113289 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,3), (3,1), (17,1), (83,1), (379,1), (839323,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_83
  · exact prime_379
  · exact prime_839323

theorem prime_53425037363873248657 : Nat.Prime 53425037363873248657 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (11,1), (31,1), (101,1), (10772254113289,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_31
  · exact prime_101
  · exact prime_10772254113289

theorem prime_3631 : Nat.Prime 3631 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,1), (5,1), (11,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

theorem prime_210599 : Nat.Prime 210599 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (29,1), (3631,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_3631

theorem prime_2753 : Nat.Prime 2753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_43

theorem prime_16519 : Nat.Prime 16519 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2753

theorem prime_32575469 : Nat.Prime 32575469 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (29,1), (16519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29
  · exact prime_16519

theorem prime_82324334351173 : Nat.Prime 82324334351173 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (210599,1), (32575469,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_210599
  · exact prime_32575469

theorem prime_3457622042749267 : Nat.Prime 3457622042749267 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (82324334351173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_82324334351173

theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (19,1), (109,1), (3457622042749267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_109
  · exact prime_3457622042749267

theorem prime_617 : Nat.Prime 617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11

theorem prime_4937 : Nat.Prime 4937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (617,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_617

theorem prime_28297 : Nat.Prime 28297 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131

theorem prime_1358257 : Nat.Prime 1358257 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (28297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_28297

theorem prime_562318399 : Nat.Prime 562318399 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (23,1), (1358257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_1358257

theorem prime_5552331871727 : Nat.Prime 5552331871727 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4937,1), (562318399,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4937
  · exact prime_562318399

theorem prime_181352306852476069537 : Nat.Prime 181352306852476069537 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (19,1), (47,1), (127,1), (5552331871727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_47
  · exact prime_127
  · exact prime_5552331871727

theorem prime_487 : Nat.Prime 487 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_4871 : Nat.Prime 4871 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_487

theorem prime_10884469 : Nat.Prime 10884469 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,2), (107,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_107
  · exact prime_173

theorem prime_9151 : Nat.Prime 9151 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61

theorem prime_1848503 : Nat.Prime 1848503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (101,1), (9151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_9151

theorem prime_373200722470799764577 : Nat.Prime 373200722470799764577 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (17,1), (4871,1), (1848503,1), (10884469,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_4871
  · exact prime_1848503
  · exact prime_10884469

theorem prime_5233 : Nat.Prime 5233 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,4), (3,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109

theorem prime_916978591 : Nat.Prime 916978591 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,3), (5,1), (11,1), (59,1), (5233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_59
  · exact prime_5233

theorem prime_12503 : Nat.Prime 12503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (19,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_47

theorem prime_36558773 : Nat.Prime 36558773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (43,1), (12503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_43
  · exact prime_12503

theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,2), (79,1), (36558773,1), (916978591,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_36558773
  · exact prime_916978591

theorem prime_593 : Nat.Prime 593 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_37

theorem prime_390347 : Nat.Prime 390347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,2), (1613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1613

theorem prime_2137 : Nat.Prime 2137 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89

theorem prime_12823 : Nat.Prime 12823 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (2137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2137

theorem prime_138103711 : Nat.Prime 138103711 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (359,1), (12823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_359
  · exact prime_12823

theorem prime_1141629180401976895873 : Nat.Prime 1141629180401976895873 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,2), (31,1), (593,1), (390347,1), (138103711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_593
  · exact prime_390347
  · exact prime_138103711

theorem prime_33403 : Nat.Prime 33403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (19,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_293

theorem prime_2299571 : Nat.Prime 2299571 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,2), (13,1), (19,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_19

theorem prime_1553 : Nat.Prime 1553 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_97

theorem prime_652261 : Nat.Prime 652261 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (7,1), (1553,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1553

theorem prime_65226101 : Nat.Prime 65226101 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (652261,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_652261

theorem prime_4889940029309876547089 : Nat.Prime 4889940029309876547089 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (61,1), (33403,1), (2299571,1), (65226101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_33403
  · exact prime_2299571
  · exact prime_65226101

theorem prime_12497 : Nat.Prime 12497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (11,1), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_71

theorem prime_367 : Nat.Prime 367 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

theorem prime_2203 : Nat.Prime 2203 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_367

theorem prime_1783 : Nat.Prime 1783 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,4), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (139,1), (1783,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_139
  · exact prime_1783

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (6939437,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_6939437

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (2203,1), (55515497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2203
  · exact prime_55515497

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,9), (3,5), (5,1), (12497,1), (733803839347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_12497
  · exact prime_733803839347

theorem prime_24071 : Nat.Prime 24071 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (29,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_83

theorem prime_288853 : Nat.Prime 288853 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (24071,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_24071

theorem prime_46751 : Nat.Prime 46751 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,3), (11,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_17

theorem prime_93503 : Nat.Prime 93503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (46751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_46751

theorem prime_3295051891199 : Nat.Prime 3295051891199 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (61,1), (93503,1), (288853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_93503
  · exact prime_288853

theorem prime_434946849638269 : Nat.Prime 434946849638269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (11,1), (3295051891199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_3295051891199

theorem prime_5770338946481798744593 : Nat.Prime 5770338946481798744593 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (23,1), (61,1), (197,1), (434946849638269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_61
  · exact prime_197
  · exact prime_434946849638269

theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,37), (3,3), (5,1), (7,1), (13,1), (19,1), (37,1), (73,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_19
  · exact prime_37
  · exact prime_73
  · exact prime_109

theorem prime_757 : Nat.Prime 757 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_409 : Nat.Prime 409 := by
  apply OMA.Pratt.verify (g := 21) (fs := [(2,3), (3,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_13907 : Nat.Prime 13907 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17,1), (409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_409

theorem prime_128083471 : Nat.Prime 128083471 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (307,1), (13907,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_307
  · exact prime_13907

theorem prime_33045535519 : Nat.Prime 33045535519 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (43,1), (128083471,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_128083471

theorem prime_550340348533427 : Nat.Prime 550340348533427 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (757,1), (33045535519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_757
  · exact prime_33045535519

theorem prime_42926547185607307 : Nat.Prime 42926547185607307 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (13,1), (550340348533427,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_550340348533427

theorem prime_10920513604018498900801 : Nat.Prime 10920513604018498900801 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,1), (5,2), (53,1), (42926547185607307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_53
  · exact prime_42926547185607307

theorem prime_124679 : Nat.Prime 124679 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (17,1), (19,1), (193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_19
  · exact prime_193

theorem prime_2489477 : Nat.Prime 2489477 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (11,1), (29,1), (1951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_29
  · exact prime_1951

theorem prime_31659321294067 : Nat.Prime 31659321294067 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (17,1), (124679,1), (2489477,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_124679
  · exact prime_2489477

theorem prime_11699557817717358904481 : Nat.Prime 11699557817717358904481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (11,1), (19,1), (43,1), (257,1), (31659321294067,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_43
  · exact prime_257
  · exact prime_31659321294067

theorem prime_1373 : Nat.Prime 1373 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7

theorem prime_829 : Nat.Prime 829 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

theorem prime_202277 : Nat.Prime 202277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (61,1), (829,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_829

theorem prime_797 : Nat.Prime 797 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_199

theorem prime_191281 : Nat.Prime 191281 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,1), (5,1), (797,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_797

theorem prime_15079116213901326178369 : Nat.Prime 15079116213901326178369 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,2), (7,2), (89,1), (113,1), (1373,1), (191281,1), (202277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_89
  · exact prime_113
  · exact prime_1373
  · exact prime_191281
  · exact prime_202277

theorem prime_162917 : Nat.Prime 162917 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,2), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_241

theorem prime_311570027 : Nat.Prime 311570027 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (29,1), (31,1), (149,1), (1163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_31
  · exact prime_149
  · exact prime_1163

theorem prime_7390441040441 : Nat.Prime 7390441040441 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (593,1), (311570027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_593
  · exact prime_311570027

theorem prime_14780882080883 : Nat.Prime 14780882080883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7390441040441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7390441040441

theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (59,1), (103,1), (162917,1), (14780882080883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_103
  · exact prime_162917
  · exact prime_14780882080883

theorem prime_2531 : Nat.Prime 2531 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (11,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_23

theorem prime_1979 : Nat.Prime 1979 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_43

theorem prime_47497 : Nat.Prime 47497 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (1979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1979

theorem prime_189989 : Nat.Prime 189989 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (47497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_47497

theorem prime_379979 : Nat.Prime 379979 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (189989,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_189989

theorem prime_97859369123353 : Nat.Prime 97859369123353 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (67,1), (197,1), (271,1), (379979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_197
  · exact prime_271
  · exact prime_379979

theorem prime_167773885276849215533569 : Nat.Prime 167773885276849215533569 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,9), (3,3), (7,2), (2531,1), (97859369123353,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2531
  · exact prime_97859369123353

theorem prime_1033 : Nat.Prime 1033 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43

theorem prime_6199 : Nat.Prime 6199 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1033,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1033

theorem prime_78697 : Nat.Prime 78697 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (1093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1093

theorem prime_1100639243449 : Nat.Prime 1100639243449 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,4), (113,1), (191,1), (78697,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113
  · exact prime_191
  · exact prime_78697

theorem prime_579017791994999956106149 : Nat.Prime 579017791994999956106149 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,7), (89,1), (109,1), (6199,1), (1100639243449,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_109
  · exact prime_6199
  · exact prime_1100639243449

theorem prime_121369 : Nat.Prime 121369 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (13,1), (389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_389

theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,40), (7,1), (79,1), (8191,1), (121369,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_79
  · exact prime_8191
  · exact prime_121369

theorem prime_263 : Nat.Prime 263 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_131

theorem prime_419 : Nat.Prime 419 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19

theorem prime_2687 : Nat.Prime 2687 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (17,1), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_79

theorem prime_7393 : Nat.Prime 7393 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

theorem prime_219974503780354777 : Nat.Prime 219974503780354777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (53,1), (79,1), (263,1), (419,1), (2687,1), (7393,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_79
  · exact prime_263
  · exact prime_419
  · exact prime_2687
  · exact prime_7393

theorem prime_1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (17,1), (43,1), (277,1), (219974503780354777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_43
  · exact prime_277
  · exact prime_219974503780354777

theorem prime_607 : Nat.Prime 607 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101

theorem prime_185450641 : Nat.Prime 185450641 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (5,1), (19,1), (67,1), (607,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_67
  · exact prime_607

theorem prime_1112703847 : Nat.Prime 1112703847 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (185450641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_185450641

theorem prime_158659669416276489761 : Nat.Prime 158659669416276489761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (13,1), (17,1), (19,1), (373,1), (569,1), (1112703847,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_19
  · exact prime_373
  · exact prime_569
  · exact prime_1112703847

theorem prime_317319338832552979523 : Nat.Prime 317319338832552979523 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (158659669416276489761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_158659669416276489761

theorem prime_3970299567472902879791777 : Nat.Prime 3970299567472902879791777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (17,1), (23,1), (317319338832552979523,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_23
  · exact prime_317319338832552979523

theorem prime_397 : Nat.Prime 397 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_2113 : Nat.Prime 2113 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,2), (43,1), (127,1), (337,1), (5419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_127
  · exact prime_337
  · exact prime_5419

theorem prime_123794003928545064364330189 : Nat.Prime 123794003928545064364330189 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (23,1), (89,1), (397,1), (683,1), (2113,1), (2932031007403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_89
  · exact prime_397
  · exact prime_683
  · exact prime_2113
  · exact prime_2932031007403

theorem prime_353 : Nat.Prime 353 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_11

theorem prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (5,1), (23,1), (89,1), (353,1), (397,1), (683,1), (2113,1), (2931542417,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_89
  · exact prime_353
  · exact prime_397
  · exact prime_683
  · exact prime_2113
  · exact prime_2931542417

theorem prime_91813 : Nat.Prime 91813 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (1093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1093

theorem prime_547 : Nat.Prime 547 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

theorem prime_1103 : Nat.Prime 1103 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29

theorem prime_1653701519 : Nat.Prime 1653701519 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (19,1), (23,1), (137,1), (1973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_23
  · exact prime_137
  · exact prime_1973

theorem prime_143675413657196977 : Nat.Prime 143675413657196977 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (547,1), (1103,1), (1653701519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_547
  · exact prime_1103
  · exact prime_1653701519

theorem prime_37866809061660057264219253397 : Nat.Prime 37866809061660057264219253397 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (19,1), (107,1), (353,1), (91813,1), (143675413657196977,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_107
  · exact prime_353
  · exact prime_91813
  · exact prime_143675413657196977

theorem prime_673 : Nat.Prime 673 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply OMA.Pratt.verify (g := 47) (fs := [(2,8), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_97
  · exact prime_193
  · exact prime_241
  · exact prime_673
  · exact prime_65537
  · exact prime_22253377

theorem prime_580231 : Nat.Prime 580231 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (5,1), (7,1), (307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_307

theorem prime_39371 : Nat.Prime 39371 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (31,1), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_127

theorem prime_423991 : Nat.Prime 423991 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,1), (7,1), (673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_673

theorem prime_218844570055711 : Nat.Prime 218844570055711 := by
  apply OMA.Pratt.verify (g := 12) (fs := [(2,1), (3,1), (5,1), (19,1), (23,1), (39371,1), (423991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_23
  · exact prime_39371
  · exact prime_423991

theorem prime_82280195167144119832390568177 : Nat.Prime 82280195167144119832390568177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (13,1), (17,1), (29,1), (71,1), (89,1), (580231,1), (218844570055711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_29
  · exact prime_71
  · exact prime_89
  · exact prime_580231
  · exact prime_218844570055711

theorem prime_859 : Nat.Prime 859 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13

theorem prime_90841 : Nat.Prime 90841 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (5,1), (757,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_757

theorem prime_137089 : Nat.Prime 137089 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,7), (3,2), (7,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17

theorem prime_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 := by
  apply OMA.Pratt.verify (g := 83) (fs := [(2,4), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (257,1), (421,1), (673,1), (859,1), (90841,1), (137089,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_97
  · exact prime_257
  · exact prime_421
  · exact prime_673
  · exact prime_859
  · exact prime_90841
  · exact prime_137089

theorem prime_6619 : Nat.Prime 6619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (1103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1103

theorem prime_1021 : Nat.Prime 1021 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (5,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

theorem prime_12253 : Nat.Prime 12253 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (1021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1021

theorem prime_2017 : Nat.Prime 2017 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_201701 : Nat.Prime 201701 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (2017,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2017

theorem prime_33885769 : Nat.Prime 33885769 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (7,1), (201701,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_201701

theorem prime_184349833435309 : Nat.Prime 184349833435309 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (37,1), (12253,1), (33885769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_12253
  · exact prime_33885769

theorem prime_84179842077657862011867889681 : Nat.Prime 84179842077657862011867889681 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,4), (3,2), (5,1), (7,1), (13,1), (17,1), (241,1), (257,1), (6619,1), (184349833435309,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_241
  · exact prime_257
  · exact prime_6619
  · exact prime_184349833435309

theorem prime_509 : Nat.Prime 509 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_127

theorem prime_1019 : Nat.Prime 1019 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (509,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_509

theorem prime_2039 : Nat.Prime 2039 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (1019,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1019

theorem prime_4079 : Nat.Prime 4079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (2039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2039

theorem prime_419651 : Nat.Prime 419651 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (7,1), (11,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_109

theorem prime_3357209 : Nat.Prime 3357209 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (419651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_419651

theorem prime_301269221243 : Nat.Prime 301269221243 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (4079,1), (3357209,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_4079
  · exact prime_3357209

theorem prime_313 : Nat.Prime 313 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

theorem prime_20021 : Nat.Prime 20021 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (7,1), (11,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13

theorem prime_1721807 : Nat.Prime 1721807 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (43,1), (20021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_20021

theorem prime_1274137181 : Nat.Prime 1274137181 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (37,1), (1721807,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_1721807

theorem prime_24725906134487 : Nat.Prime 24725906134487 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (31,1), (313,1), (1274137181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_313
  · exact prime_1274137181

theorem prime_17631969887860014158574508770817 : Nat.Prime 17631969887860014158574508770817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,9), (3,1), (23,1), (67,1), (301269221243,1), (24725906134487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_67
  · exact prime_301269221243
  · exact prime_24725906134487

theorem prime_7494271 : Nat.Prime 7494271 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (127,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_127
  · exact prime_281

theorem prime_167 : Nat.Prime 167 := by decide +kernel

theorem prime_1877 : Nat.Prime 1877 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_67

theorem prime_422542733 : Nat.Prime 422542733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (167,1), (337,1), (1877,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_167
  · exact prime_337
  · exact prime_1877

theorem prime_31051 : Nat.Prime 31051 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,3), (5,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

theorem prime_21797803 : Nat.Prime 21797803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (13,1), (31051,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_31051

theorem prime_20946001591429012199281424246257 : Nat.Prime 20946001591429012199281424246257 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (53,1), (101,1), (1181,1), (7494271,1), (21797803,1), (422542733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_101
  · exact prime_1181
  · exact prime_7494271
  · exact prime_21797803
  · exact prime_422542733

theorem prime_677 : Nat.Prime 677 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_13

theorem prime_18061 : Nat.Prime 18061 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (7,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_43

theorem prime_1259 : Nat.Prime 1259 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37

theorem prime_78059 : Nat.Prime 78059 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (31,1), (1259,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_1259

theorem prime_1358382719 : Nat.Prime 1358382719 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (7,1), (11,1), (113,1), (78059,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_113
  · exact prime_78059

theorem prime_57503 : Nat.Prime 57503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (28751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_28751

theorem prime_296370463 : Nat.Prime 296370463 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (859,1), (57503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_859
  · exact prime_57503

theorem prime_2415507092167373383 : Nat.Prime 2415507092167373383 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (296370463,1), (1358382719,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_296370463
  · exact prime_1358382719

theorem prime_94455684953484563055991838558081 : Nat.Prime 94455684953484563055991838558081 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (19,1), (263,1), (677,1), (18061,1), (2415507092167373383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_263
  · exact prime_677
  · exact prime_18061
  · exact prime_2415507092167373383

theorem prime_10384593717069655112945804582584321 : Nat.Prime 10384593717069655112945804582584321 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,57), (3,1), (5,1), (17,1), (29,1), (43,1), (113,1), (127,1), (15790321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_29
  · exact prime_43
  · exact prime_113
  · exact prime_127
  · exact prime_15790321

theorem prime_582971 : Nat.Prime 582971 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (97,1), (601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_97
  · exact prime_601

theorem prime_31728297889 : Nat.Prime 31728297889 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,5), (3,3), (7,1), (17,1), (421,1), (733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_421
  · exact prime_733

theorem prime_751 : Nat.Prime 751 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_99133 : Nat.Prime 99133 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (11,1), (751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_751

theorem prime_2333 : Nat.Prime 2333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_53

theorem prime_223969 : Nat.Prime 223969 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,5), (3,1), (2333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2333

theorem prime_1021325068343 : Nat.Prime 1021325068343 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (23,1), (99133,1), (223969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_99133
  · exact prime_223969

theorem prime_1231386428375819529861227 : Nat.Prime 1231386428375819529861227 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (31728297889,1), (1021325068343,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_31728297889
  · exact prime_1021325068343

theorem prime_12243864122465612155106392056552353 : Nat.Prime 12243864122465612155106392056552353 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (13,1), (41,1), (582971,1), (1231386428375819529861227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_41
  · exact prime_582971
  · exact prime_1231386428375819529861227

theorem prime_2963 : Nat.Prime 2963 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1481

theorem prime_36753053 : Nat.Prime 36753053 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (443,1), (2963,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_443
  · exact prime_2963

theorem prime_2683 : Nat.Prime 2683 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149

theorem prime_9749 : Nat.Prime 9749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (2437,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2437

theorem prime_116989 : Nat.Prime 116989 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (9749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9749

theorem prime_1255525949 : Nat.Prime 1255525949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (2683,1), (116989,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2683
  · exact prime_116989

theorem prime_1549 : Nat.Prime 1549 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43

theorem prime_6197 : Nat.Prime 6197 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1549,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_1549

theorem prime_1335912079 : Nat.Prime 1335912079 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (19,1), (31,1), (61,1), (6197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_31
  · exact prime_61
  · exact prime_6197

theorem prime_32061889897 : Nat.Prime 32061889897 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (1335912079,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1335912079

theorem prime_25136521679249 : Nat.Prime 25136521679249 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,2), (32061889897,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_32061889897

theorem prime_37414057161322375957408148834323969 : Nat.Prime 37414057161322375957408148834323969 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,9), (3,2), (7,1), (36753053,1), (1255525949,1), (25136521679249,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_36753053
  · exact prime_1255525949
  · exact prime_25136521679249

theorem prime_1949 : Nat.Prime 1949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_487

theorem prime_109367 : Nat.Prime 109367 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (149,1), (367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_149
  · exact prime_367

theorem prime_317371 : Nat.Prime 317371 := by
  apply OMA.Pratt.verify (g := 12) (fs := [(2,1), (3,1), (5,1), (71,1), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_71
  · exact prime_149

theorem prime_33641327 : Nat.Prime 33641327 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (53,1), (317371,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_317371

theorem prime_34061 : Nat.Prime 34061 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (13,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_131

theorem prime_821 : Nat.Prime 821 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41

theorem prime_16421 : Nat.Prime 16421 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_821

theorem prime_32843 : Nat.Prime 32843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (16421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_16421

theorem prime_65687 : Nat.Prime 65687 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (32843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_32843

theorem prime_572765416193 : Nat.Prime 572765416193 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (34061,1), (65687,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_34061
  · exact prime_65687

theorem prime_37802517468739 : Nat.Prime 37802517468739 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (572765416193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_572765416193

theorem prime_335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (17,1), (569,1), (1949,1), (109367,1), (33641327,1), (37802517468739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_569
  · exact prime_1949
  · exact prime_109367
  · exact prime_33641327
  · exact prime_37802517468739

theorem prime_378953 : Nat.Prime 378953 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (67,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_67
  · exact prime_101

theorem prime_2953 : Nat.Prime 2953 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,2), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41

theorem prime_1252073 : Nat.Prime 1252073 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (53,1), (2953,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_2953

theorem prime_599 : Nat.Prime 599 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (13,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_23

theorem prime_2150411 : Nat.Prime 2150411 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (359,1), (599,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_359
  · exact prime_599

theorem prime_4300823 : Nat.Prime 4300823 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (2150411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2150411

theorem prime_8601647 : Nat.Prime 8601647 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4300823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_4300823

theorem prime_2843 : Nat.Prime 2843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29

theorem prime_90977 : Nat.Prime 90977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (2843,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2843

theorem prime_749650481 : Nat.Prime 749650481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (103,1), (90977,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103
  · exact prime_90977

theorem prime_64589225536022735560889 : Nat.Prime 64589225536022735560889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1252073,1), (8601647,1), (749650481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_1252073
  · exact prime_8601647
  · exact prime_749650481

theorem prime_52379240878942186737271918124381 : Nat.Prime 52379240878942186737271918124381 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (107,1), (378953,1), (64589225536022735560889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_107
  · exact prime_378953
  · exact prime_64589225536022735560889

theorem prime_442499826945303593556473164314770689 : Nat.Prime 442499826945303593556473164314770689 := by
  apply OMA.Pratt.verify (g := 46) (fs := [(2,8), (3,1), (11,1), (52379240878942186737271918124381,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_52379240878942186737271918124381

theorem prime_39383 : Nat.Prime 39383 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (29,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29
  · exact prime_97

theorem prime_941 : Nat.Prime 941 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47

theorem prime_7529 : Nat.Prime 7529 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (941,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_941

theorem prime_2293 : Nat.Prime 2293 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_191

theorem prime_880513 : Nat.Prime 880513 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,1), (2293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2293

theorem prime_5283079 : Nat.Prime 5283079 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (880513,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_880513

theorem prime_1777 : Nat.Prime 1777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

theorem prime_833171329 : Nat.Prime 833171329 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,7), (3,2), (11,1), (37,1), (1777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_37
  · exact prime_1777

theorem prime_1224761853631 : Nat.Prime 1224761853631 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,1), (3,1), (5,1), (7,2), (833171329,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_833171329

theorem prime_12382342340209411 : Nat.Prime 12382342340209411 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (337,1), (1224761853631,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_337
  · exact prime_1224761853631

theorem prime_6017818377341773747 : Nat.Prime 6017818377341773747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,5), (12382342340209411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_12382342340209411

theorem prime_9200725871078697500072796227876997617 : Nat.Prime 9200725871078697500072796227876997617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (61,1), (7529,1), (39383,1), (5283079,1), (6017818377341773747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_7529
  · exact prime_39383
  · exact prime_5283079
  · exact prime_6017818377341773747

theorem prime_20249 : Nat.Prime 20249 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (2531,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2531

theorem prime_557 : Nat.Prime 557 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_139

theorem prime_66841 : Nat.Prime 66841 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (557,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_557

theorem prime_5105341 : Nat.Prime 5105341 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (5,1), (113,1), (251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_113
  · exact prime_251

theorem prime_38039 : Nat.Prime 38039 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (11,1), (13,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_19

theorem prime_76079 : Nat.Prime 76079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (38039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_38039

theorem prime_608633 : Nat.Prime 608633 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (76079,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_76079

theorem prime_20528439005046674987321 : Nat.Prime 20528439005046674987321 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1), (353,1), (66841,1), (608633,1), (5105341,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_353
  · exact prime_66841
  · exact prime_608633
  · exact prime_5105341

theorem prime_347464358599420020835395247 : Nat.Prime 347464358599420020835395247 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (7,1), (13,1), (31,1), (20528439005046674987321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_31
  · exact prime_20528439005046674987321

theorem prime_63406006407727721042109834220642811713 : Nat.Prime 63406006407727721042109834220642811713 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,1), (11,1), (17,1), (251,1), (20249,1), (347464358599420020835395247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17
  · exact prime_251
  · exact prime_20249
  · exact prime_347464358599420020835395247

theorem prime_9767 : Nat.Prime 9767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_257

theorem prime_414570151 : Nat.Prime 414570151 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5), (5,2), (149,1), (229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_149
  · exact prime_229

theorem prime_1150846739177 : Nat.Prime 1150846739177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (347,1), (414570151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_347
  · exact prime_414570151

theorem prime_11701 : Nat.Prime 11701 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,2), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

theorem prime_4603 : Nat.Prime 4603 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (13,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_59

theorem prime_21211 : Nat.Prime 21211 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (7,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_101

theorem prime_1562147729 : Nat.Prime 1562147729 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (4603,1), (21211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4603
  · exact prime_21211

theorem prime_2543176502813 : Nat.Prime 2543176502813 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (37,1), (1562147729,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_37
  · exact prime_1562147729

theorem prime_661225890731381 : Nat.Prime 661225890731381 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (13,1), (2543176502813,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_2543176502813

theorem prime_99183883609707151 : Nat.Prime 99183883609707151 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,1), (5,2), (661225890731381,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_661225890731381

theorem prime_6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (11701,1), (99183883609707151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11701
  · exact prime_99183883609707151

theorem prime_275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (11,1), (9767,1), (1150846739177,1), (6963303732703100243107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_9767
  · exact prime_1150846739177
  · exact prime_6963303732703100243107

theorem prime_433 : Nat.Prime 433 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_269 : Nat.Prime 269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_67

theorem prime_38737 : Nat.Prime 38737 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_269

theorem prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,3), (5,1), (7,1), (13,1), (19,1), (37,1), (73,1), (97,1), (109,1), (241,1), (257,1), (433,1), (577,1), (673,1), (38737,1), (487824887233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_19
  · exact prime_37
  · exact prime_73
  · exact prime_97
  · exact prime_109
  · exact prime_241
  · exact prime_257
  · exact prime_433
  · exact prime_577
  · exact prime_673
  · exact prime_38737
  · exact prime_487824887233

theorem prime_331 : Nat.Prime 331 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

theorem prime_13903 : Nat.Prime 13903 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (331,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_331

theorem prime_192613 : Nat.Prime 192613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (7,1), (2293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2293

theorem prime_9344311 : Nat.Prime 9344311 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (41,1), (71,1), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_71
  · exact prime_107

theorem prime_3476083693 : Nat.Prime 3476083693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (31,1), (9344311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_9344311

theorem prime_2473 : Nat.Prime 2473 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_1607825897 : Nat.Prime 1607825897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (181,1), (449,1), (2473,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_181
  · exact prime_449
  · exact prime_2473

theorem prime_8171 : Nat.Prime 8171 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (19,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_43

theorem prime_44285823139 : Nat.Prime 44285823139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (463,1), (1951,1), (8171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_463
  · exact prime_1951
  · exact prime_8171

theorem prime_16633 : Nat.Prime 16633 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,3), (7,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

theorem prime_367711 : Nat.Prime 367711 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (17,1), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_103

theorem prime_428129594411 : Nat.Prime 428129594411 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (7,1), (16633,1), (367711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_16633
  · exact prime_367711

theorem prime_9008702925596263 : Nat.Prime 9008702925596263 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (167,1), (428129594411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_167
  · exact prime_428129594411

theorem prime_111613121628222758928494408738855947447 : Nat.Prime 111613121628222758928494408738855947447 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (29,1), (1607825897,1), (44285823139,1), (9008702925596263,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_1607825897
  · exact prime_44285823139
  · exact prime_9008702925596263

theorem prime_1113767094422199900605896348724787045161997478687751948513969 : Nat.Prime 1113767094422199900605896348724787045161997478687751948513969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (67,1), (13903,1), (192613,1), (3476083693,1), (111613121628222758928494408738855947447,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_13903
  · exact prime_192613
  · exact prime_3476083693
  · exact prime_111613121628222758928494408738855947447

theorem prime_1789 : Nat.Prime 1789 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149

theorem prime_5039 : Nat.Prime 5039 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (11,1), (229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_229

theorem prime_10079 : Nat.Prime 10079 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5039,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5039

theorem prime_761 : Nat.Prime 761 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (5,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

theorem prime_9133 : Nat.Prime 9133 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_761

theorem prime_876769 : Nat.Prime 876769 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (9133,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9133

theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (1789,1), (10079,1), (876769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_1789
  · exact prime_10079
  · exact prime_876769

theorem prime_8861 : Nat.Prime 8861 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_443

theorem prime_1699 : Nat.Prime 1699 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_283

theorem prime_10608557 : Nat.Prime 10608557 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (223,1), (1699,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_223
  · exact prime_1699

theorem prime_16879 : Nat.Prime 16879 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (29,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_97

theorem prime_100297 : Nat.Prime 100297 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,2), (7,1), (199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_199

theorem prime_1604753 : Nat.Prime 1604753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (100297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_100297

theorem prime_41723579 : Nat.Prime 41723579 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (1604753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1604753

theorem prime_83447159 : Nat.Prime 83447159 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (41723579,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_41723579

theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (16879,1), (83447159,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_16879
  · exact prime_83447159

theorem prime_20939 : Nat.Prime 20939 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (19,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29

theorem prime_10948139 : Nat.Prime 10948139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (29,2), (283,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_29
  · exact prime_283

theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (7,1), (10948139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_10948139

theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (6130957841,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6130957841

theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (20939,1), (220714482277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_20939
  · exact prime_220714482277

theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (8861,1), (10608557,1), (25353082741699,1), (9243081088796207,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_8861
  · exact prime_10608557
  · exact prime_25353082741699
  · exact prime_9243081088796207

theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply OMA.Pratt.verify (g := 43) (fs := [(2,11), (3,1), (5,1), (7,1), (13,1), (31618624099079,1), (1057372046781162536274034354686893329625329,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_31618624099079
  · exact prime_1057372046781162536274034354686893329625329

theorem prime_286453 : Nat.Prime 286453 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (73,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_109

theorem prime_12183418997 : Nat.Prime 12183418997 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,3), (31,1), (286453,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_31
  · exact prime_286453

theorem prime_5581 : Nat.Prime 5581 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

theorem prime_233 : Nat.Prime 233 := by decide +kernel

theorem prime_525649 : Nat.Prime 525649 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (47,1), (233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_233

theorem prime_274213858833569 : Nat.Prime 274213858833569 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (23,1), (127,1), (5581,1), (525649,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_127
  · exact prime_5581
  · exact prime_525649

theorem prime_54294344049046663 : Nat.Prime 54294344049046663 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (11,1), (274213858833569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_274213858833569

theorem prime_1109 : Nat.Prime 1109 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_277

theorem prime_2777 : Nat.Prime 2777 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_347

theorem prime_12318773 : Nat.Prime 12318773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1109,1), (2777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1109
  · exact prime_2777

theorem prime_66915574937 : Nat.Prime 66915574937 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (97,1), (12318773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_97
  · exact prime_12318773

theorem prime_14947 : Nat.Prime 14947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (47,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_53

theorem prime_30817 : Nat.Prime 30817 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,2), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107

theorem prime_123269 : Nat.Prime 123269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (30817,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_30817

theorem prime_15739 : Nat.Prime 15739 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (43,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_61

theorem prime_77624749 : Nat.Prime 77624749 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (137,1), (15739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137
  · exact prime_15739

theorem prime_67221155606245628291 : Nat.Prime 67221155606245628291 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (47,1), (14947,1), (123269,1), (77624749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47
  · exact prime_14947
  · exact prime_123269
  · exact prime_77624749

theorem prime_1151524422482295553314574782122753 : Nat.Prime 1151524422482295553314574782122753 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (66915574937,1), (67221155606245628291,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_66915574937
  · exact prime_67221155606245628291

theorem prime_23877558370585153535255125267231814835993843079185883107034076803873 : Nat.Prime 23877558370585153535255125267231814835993843079185883107034076803873 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,5), (3,3), (7,1), (71,1), (73,1), (12183418997,1), (54294344049046663,1), (1151524422482295553314574782122753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_73
  · exact prime_12183418997
  · exact prime_54294344049046663
  · exact prime_1151524422482295553314574782122753

theorem prime_8641 : Nat.Prime 8641 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,6), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_631 : Nat.Prime 631 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_6311 : Nat.Prime 6311 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (631,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_631

theorem prime_19741073063 : Nat.Prime 19741073063 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (181,1), (6311,1), (8641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_181
  · exact prime_6311
  · exact prime_8641

theorem prime_13640108067920568175723 : Nat.Prime 13640108067920568175723 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (11,1), (19,1), (23,1), (29,1), (263,1), (349,1), (19741073063,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_23
  · exact prime_29
  · exact prime_263
  · exact prime_349
  · exact prime_19741073063

theorem prime_3943 : Nat.Prime 3943 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

theorem prime_15773 : Nat.Prime 15773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3943,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3943

theorem prime_31547 : Nat.Prime 31547 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (15773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_15773

theorem prime_820223 : Nat.Prime 820223 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (13,1), (31547,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31547

theorem prime_11483123 : Nat.Prime 11483123 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (820223,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_820223

theorem prime_22966247 : Nat.Prime 22966247 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11483123,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_11483123

theorem prime_2281099517029 : Nat.Prime 2281099517029 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (31,1), (89,1), (22966247,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_89
  · exact prime_22966247

theorem prime_218611 : Nat.Prime 218611 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (5,1), (7,1), (347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_347

theorem prime_1531 : Nat.Prime 1531 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

theorem prime_4346761 : Nat.Prime 4346761 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,3), (3,1), (5,1), (11,1), (37,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_37
  · exact prime_89

theorem prime_146407604003 : Nat.Prime 146407604003 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (1531,1), (4346761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1531
  · exact prime_4346761

theorem prime_74922425215946565875713 : Nat.Prime 74922425215946565875713 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,11), (3,2), (127,1), (218611,1), (146407604003,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_127
  · exact prime_218611
  · exact prime_146407604003

theorem prime_2734488127595793319170560907856266833 : Nat.Prime 2734488127595793319170560907856266833 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (2281099517029,1), (74922425215946565875713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2281099517029
  · exact prime_74922425215946565875713

theorem prime_197107422273014301919781414466039325387889623676342705850752210599969 : Nat.Prime 197107422273014301919781414466039325387889623676342705850752210599969 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,5), (3,3), (31,1), (191,1), (1033,1), (13640108067920568175723,1), (2734488127595793319170560907856266833,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_191
  · exact prime_1033
  · exact prime_13640108067920568175723
  · exact prime_2734488127595793319170560907856266833

theorem prime_2129 : Nat.Prime 2129 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19

theorem prime_4259 : Nat.Prime 4259 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (2129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_2129

theorem prime_59627 : Nat.Prime 59627 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (4259,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4259

theorem prime_691 : Nat.Prime 691 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

theorem prime_523 : Nat.Prime 523 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

theorem prime_1051 : Nat.Prime 1051 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (5,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_36278419 : Nat.Prime 36278419 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (523,1), (1051,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_523
  · exact prime_1051

theorem prime_145113677 : Nat.Prime 145113677 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (36278419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_36278419

theorem prime_1804923914527 : Nat.Prime 1804923914527 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (691,1), (145113677,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_691
  · exact prime_145113677

theorem prime_2888381 : Nat.Prime 2888381 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (11,1), (19,1), (691,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_691

theorem prime_207963433 : Nat.Prime 207963433 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (2888381,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2888381

theorem prime_24584552300028816451 : Nat.Prime 24584552300028816451 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,5), (5,2), (19,1), (31,1), (16519,1), (207963433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_31
  · exact prime_16519
  · exact prime_207963433

theorem prime_97583 : Nat.Prime 97583 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (97,1), (503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_503

theorem prime_160621619 : Nat.Prime 160621619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (823,1), (97583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_823
  · exact prime_97583

theorem prime_964037143778767 : Nat.Prime 964037143778767 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (71,1), (73,1), (193,1), (160621619,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_73
  · exact prime_193
  · exact prime_160621619

theorem prime_1244086077897923698433 : Nat.Prime 1244086077897923698433 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (71,2), (964037143778767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_964037143778767

theorem prime_5941755108040483583716009 : Nat.Prime 5941755108040483583716009 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (199,1), (1244086077897923698433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_199
  · exact prime_1244086077897923698433

theorem prime_13658812865194719458678173652963888108643103227528571 : Nat.Prime 13658812865194719458678173652963888108643103227528571 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (7,3), (13,1), (233,1), (24584552300028816451,1), (5941755108040483583716009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_233
  · exact prime_24584552300028816451
  · exact prime_5941755108040483583716009

theorem prime_218541005843115511338850778447422209738289651640457137 : Nat.Prime 218541005843115511338850778447422209738289651640457137 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (13658812865194719458678173652963888108643103227528571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_13658812865194719458678173652963888108643103227528571

theorem prime_561089862628529469701880307617682175171538701774485416358584106265670728689 : Nat.Prime 561089862628529469701880307617682175171538701774485416358584106265670728689 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (7,1), (71,1), (59627,1), (1804923914527,1), (218541005843115511338850778447422209738289651640457137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_59627
  · exact prime_1804923914527
  · exact prime_218541005843115511338850778447422209738289651640457137

theorem prime_431 : Nat.Prime 431 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43

theorem prime_430139 : Nat.Prime 430139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (431,1), (499,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_431
  · exact prime_499

theorem prime_641 : Nat.Prime 641 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5

theorem prime_163 : Nat.Prime 163 := by decide +kernel

theorem prime_96497 : Nat.Prime 96497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (37,1), (163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_163

theorem prime_2894911 : Nat.Prime 2894911 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (96497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_96497

theorem prime_1406926747 : Nat.Prime 1406926747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,5), (2894911,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2894911

theorem prime_1181818467481 : Nat.Prime 1181818467481 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (5,1), (7,1), (1406926747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1406926747

theorem prime_1515091275310643 : Nat.Prime 1515091275310643 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (641,1), (1181818467481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_641
  · exact prime_1181818467481

theorem prime_252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (97,1), (430139,1), (1515091275310643,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_430139
  · exact prime_1515091275310643

theorem prime_9803 : Nat.Prime 9803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,2), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_29

theorem prime_2269 : Nat.Prime 2269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,4), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

theorem prime_63533 : Nat.Prime 63533 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (2269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2269

theorem prime_2491255997 : Nat.Prime 2491255997 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (9803,1), (63533,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_9803
  · exact prime_63533

theorem prime_36767 : Nat.Prime 36767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (31,1), (593,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_593

theorem prime_8423 : Nat.Prime 8423 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_4211

theorem prime_172186773197 : Nat.Prime 172186773197 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (139,1), (8423,1), (36767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_8423
  · exact prime_36767

theorem prime_12375752136761179 : Nat.Prime 12375752136761179 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (11,3), (172186773197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_172186773197

theorem prime_148509025641134149 : Nat.Prime 148509025641134149 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (12375752136761179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_12375752136761179

theorem prime_971851 : Nat.Prime 971851 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (11,1), (19,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_31

theorem prime_521 : Nat.Prime 521 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

theorem prime_953431 : Nat.Prime 953431 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (61,1), (521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_521

theorem prime_17161759 : Nat.Prime 17161759 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (953431,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_953431

theorem prime_161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,3), (113,1), (137,1), (2503,1), (971851,1), (17161759,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_113
  · exact prime_137
  · exact prime_2503
  · exact prime_971851
  · exact prime_17161759

theorem prime_302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (79,1), (2491255997,1), (148509025641134149,1), (161570233917996756046751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_2491255997
  · exact prime_148509025641134149
  · exact prime_161570233917996756046751

theorem prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (17,1), (37,1), (252859540275487731718277,1), (302231429220543108236732017630881391885393600268795969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37
  · exact prime_252859540275487731718277
  · exact prime_302231429220543108236732017630881391885393600268795969

end OMA.CunninghamPrimes
