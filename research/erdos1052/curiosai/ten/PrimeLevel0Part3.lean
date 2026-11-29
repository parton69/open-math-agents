import CunninghamPrimes

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_25507121 : Nat.Prime 25507121 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (19,1), (97,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_97
  · exact OMA.CunninghamPrimes.prime_173

theorem prime_116131 : Nat.Prime 116131 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (7,2), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_79

theorem prime_28322881 : Nat.Prime 28322881 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,1), (5,1), (163,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_163
  · exact OMA.CunninghamPrimes.prime_181

theorem prime_28564009 : Nat.Prime 28564009 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (11,1), (257,1), (421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_257
  · exact OMA.CunninghamPrimes.prime_421

theorem prime_3491 : Nat.Prime 3491 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (349,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_349

theorem prime_31815461 : Nat.Prime 31815461 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (5,1), (179,1), (8887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_179
  · exact OMA.CunninghamPrimes.prime_8887

theorem prime_9277 : Nat.Prime 9277 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_773

theorem prime_33975937 : Nat.Prime 33975937 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,4), (29,1), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_113

theorem prime_35679139 : Nat.Prime 35679139 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (11,1), (193,1), (2801,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_193
  · exact OMA.CunninghamPrimes.prime_2801

theorem prime_38369587 : Nat.Prime 38369587 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (149,1), (167,1), (257,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_149
  · exact OMA.CunninghamPrimes.prime_167
  · exact OMA.CunninghamPrimes.prime_257

theorem prime_42667 : Nat.Prime 42667 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (13,1), (547,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_547

theorem prime_3583 : Nat.Prime 3583 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (199,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_199

theorem prime_19333 : Nat.Prime 19333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_179

theorem prime_61176403 : Nat.Prime 61176403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,2), (139,1), (499,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_139
  · exact OMA.CunninghamPrimes.prime_499

theorem prime_62020897 : Nat.Prime 62020897 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,5), (3,1), (7,1), (17,1), (61,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_89

theorem prime_1559 : Nat.Prime 1559 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (19,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_41

theorem prime_91185761 : Nat.Prime 91185761 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,5), (5,1), (37,1), (73,1), (211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_211

theorem prime_3719 : Nat.Prime 3719 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (11,1), (13,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_95110361 : Nat.Prime 95110361 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (59,1), (191,1), (211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_191
  · exact OMA.CunninghamPrimes.prime_211

theorem prime_1607 : Nat.Prime 1607 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_73

theorem prime_104124649 : Nat.Prime 104124649 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (53,1), (109,1), (751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_53
  · exact OMA.CunninghamPrimes.prime_109
  · exact OMA.CunninghamPrimes.prime_751

theorem prime_112102729 : Nat.Prime 112102729 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (101,1), (103,1), (449,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_103
  · exact OMA.CunninghamPrimes.prime_449

theorem prime_1289 : Nat.Prime 1289 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (7,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_131147801 : Nat.Prime 131147801 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,2), (7,1), (113,1), (829,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_113
  · exact OMA.CunninghamPrimes.prime_829

theorem prime_111427 : Nat.Prime 111427 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,2), (379,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_379

theorem prime_7331 : Nat.Prime 7331 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_733

theorem prime_10613 : Nat.Prime 10613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (379,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_379

theorem prime_223439473 : Nat.Prime 223439473 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,4), (3,5), (101,1), (569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_569

theorem prime_3547 : Nat.Prime 3547 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_197

theorem prime_128657 : Nat.Prime 128657 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,4), (11,1), (17,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_43

theorem prime_21139 : Nat.Prime 21139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (13,1), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_271

theorem prime_355011619 : Nat.Prime 355011619 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (13,1), (19,1), (421,1), (569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_421
  · exact OMA.CunninghamPrimes.prime_569

theorem prime_20611 : Nat.Prime 20611 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_229

theorem prime_9283 : Nat.Prime 9283 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (7,1), (13,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_411233 : Nat.Prime 411233 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (71,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_181

theorem prime_275969 : Nat.Prime 275969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (7,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_326779 : Nat.Prime 326779 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (107,1), (509,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_107
  · exact OMA.CunninghamPrimes.prime_509

theorem prime_482851777 : Nat.Prime 482851777 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (3,1), (11,1), (37,2), (167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_167

theorem prime_13807 : Nat.Prime 13807 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (13,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_408913 : Nat.Prime 408913 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (7,1), (1217,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_1217

theorem prime_670297921 : Nat.Prime 670297921 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,1), (5,1), (37,1), (113,1), (167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_113
  · exact OMA.CunninghamPrimes.prime_167

theorem prime_1063 : Nat.Prime 1063 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_288403 : Nat.Prime 288403 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (71,1), (677,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_677

theorem prime_9769 : Nat.Prime 9769 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (11,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_37

theorem prime_70183 : Nat.Prime 70183 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (557,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_557

theorem prime_2339 : Nat.Prime 2339 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_167

theorem prime_1330725593 : Nat.Prime 1330725593 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (17,1), (31,1), (67,1), (673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_67
  · exact OMA.CunninghamPrimes.prime_673

theorem prime_1484463163 : Nat.Prime 1484463163 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (13,1), (37,1), (197,1), (373,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_197
  · exact OMA.CunninghamPrimes.prime_373

theorem prime_1591582393 : Nat.Prime 1591582393 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (43,1), (349,1), (491,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_349
  · exact OMA.CunninghamPrimes.prime_491

theorem prime_6133 : Nat.Prime 6133 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_73

theorem prime_1884103651 : Nat.Prime 1884103651 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,2), (5,2), (11,1), (13,1), (19,1), (23,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_67

theorem prime_146423 : Nat.Prime 146423 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (179,1), (409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_179
  · exact OMA.CunninghamPrimes.prime_409

theorem prime_2745098189 : Nat.Prime 2745098189 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,2), (17,1), (19,1), (131,1), (331,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_131
  · exact OMA.CunninghamPrimes.prime_331

theorem prime_2790467761 : Nat.Prime 2790467761 := by
  apply OMA.Pratt.verify (g := 41) (fs := [(2,4), (3,1), (5,1), (103,1), (157,1), (719,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_103
  · exact OMA.CunninghamPrimes.prime_157
  · exact OMA.CunninghamPrimes.prime_719

theorem prime_2357 : Nat.Prime 2357 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_31

theorem prime_2983001129 : Nat.Prime 2983001129 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (103,1), (331,1), (10937,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_103
  · exact OMA.CunninghamPrimes.prime_331
  · exact OMA.CunninghamPrimes.prime_10937

theorem prime_17599 : Nat.Prime 17599 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (7,1), (419,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_419

theorem prime_14153 : Nat.Prime 14153 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (29,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_61

theorem prime_3689800577 : Nat.Prime 3689800577 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (7,1), (11,1), (23,1), (41,1), (397,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_397

theorem prime_4826612561 : Nat.Prime 4826612561 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,4), (5,1), (7,1), (11,2), (19,1), (23,1), (163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_163

theorem prime_9258961 : Nat.Prime 9258961 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,4), (3,1), (5,1), (173,1), (223,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_173
  · exact OMA.CunninghamPrimes.prime_223

theorem prime_32971 : Nat.Prime 32971 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,1), (5,1), (7,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_157

theorem prime_199753 : Nat.Prime 199753 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (7,1), (29,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_41

theorem prime_1151 : Nat.Prime 1151 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (5,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_17183 : Nat.Prime 17183 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,2), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_71

theorem prime_7461759101 : Nat.Prime 7461759101 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (5,2), (389,1), (433,1), (443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_389
  · exact OMA.CunninghamPrimes.prime_433
  · exact OMA.CunninghamPrimes.prime_443

theorem prime_20287 : Nat.Prime 20287 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_13291 : Nat.Prime 13291 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_443

theorem prime_2207 : Nat.Prime 2207 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (1103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_1103

theorem prime_10240246321 : Nat.Prime 10240246321 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (5,1), (179,1), (349,1), (683,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_179
  · exact OMA.CunninghamPrimes.prime_349
  · exact OMA.CunninghamPrimes.prime_683

theorem prime_71287 : Nat.Prime 71287 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (109,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_109

theorem prime_8311 : Nat.Prime 8311 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_277

theorem prime_6491 : Nat.Prime 6491 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (11,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_3299 : Nat.Prime 3299 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (17,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_97

theorem prime_54293 : Nat.Prime 54293 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,2), (277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_277

theorem prime_2711 : Nat.Prime 2711 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_271

theorem prime_13625405957 : Nat.Prime 13625405957 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (17,1), (59,1), (67,1), (173,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_67
  · exact OMA.CunninghamPrimes.prime_173
  · exact OMA.CunninghamPrimes.prime_293

theorem prime_3581 : Nat.Prime 3581 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_179

theorem prime_10487 : Nat.Prime 10487 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,2), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_107

theorem prime_22988734297 : Nat.Prime 22988734297 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,1), (11,1), (17,1), (19,1), (257,1), (1049,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_257
  · exact OMA.CunninghamPrimes.prime_1049

theorem prime_48787 : Nat.Prime 48787 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (47,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_173

theorem prime_3019 : Nat.Prime 3019 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_503

theorem prime_35273039401 : Nat.Prime 35273039401 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,2), (5,2), (47,1), (293,1), (1423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_293
  · exact OMA.CunninghamPrimes.prime_1423

theorem prime_31751 : Nat.Prime 31751 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,3), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_127

theorem prime_5429251 : Nat.Prime 5429251 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,3), (19,1), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_127

theorem prime_6277 : Nat.Prime 6277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (523,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_523

theorem prime_65393 : Nat.Prime 65393 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (61,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_67

theorem prime_58745093521 : Nat.Prime 58745093521 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,1), (5,1), (29,1), (61,1), (179,1), (773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_179
  · exact OMA.CunninghamPrimes.prime_773

theorem prime_3709 : Nat.Prime 3709 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_103

theorem prime_16025741 : Nat.Prime 16025741 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (19,1), (181,1), (233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_181
  · exact OMA.CunninghamPrimes.prime_233

theorem prime_3347 : Nat.Prime 3347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_239

theorem prime_17293 : Nat.Prime 17293 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (11,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_131

theorem prime_2351 : Nat.Prime 2351 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,2), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47

theorem prime_1118009 : Nat.Prime 1118009 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (29,1), (61,1), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_79

theorem prime_4637 : Nat.Prime 4637 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_61

theorem prime_4889 : Nat.Prime 4889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_47

theorem prime_2663 : Nat.Prime 2663 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_2693 : Nat.Prime 2693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_673

theorem prime_58789 : Nat.Prime 58789 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (23,1), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_71

theorem prime_2887 : Nat.Prime 2887 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (13,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_37

theorem prime_15271 : Nat.Prime 15271 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,1), (5,1), (509,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_509

theorem prime_199061567251 : Nat.Prime 199061567251 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,3), (7,1), (13,1), (23,1), (211,1), (601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_211
  · exact OMA.CunninghamPrimes.prime_601

theorem prime_43441 : Nat.Prime 43441 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (5,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_181

theorem prime_6737 : Nat.Prime 6737 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_421

theorem prime_40897 : Nat.Prime 40897 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,2), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71

theorem prime_14051 : Nat.Prime 14051 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_281

theorem prime_19603 : Nat.Prime 19603 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,4), (11,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_7487 : Nat.Prime 7487 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (19,1), (197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_197

theorem prime_443418473521 : Nat.Prime 443418473521 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,4), (3,2), (5,1), (11,1), (41,1), (521,1), (2621,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_521
  · exact OMA.CunninghamPrimes.prime_2621

theorem prime_213641 : Nat.Prime 213641 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,2), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_109

theorem prime_77243 : Nat.Prime 77243 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (3511,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_3511

theorem prime_1567 : Nat.Prime 1567 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29

theorem prime_1931 : Nat.Prime 1931 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_193

theorem prime_31271 : Nat.Prime 31271 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (53,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_53
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_33791 : Nat.Prime 33791 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (5,1), (31,1), (109,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_109

theorem prime_34337 : Nat.Prime 34337 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (29,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_37

theorem prime_11044321 : Nat.Prime 11044321 := by
  apply OMA.Pratt.verify (g := 26) (fs := [(2,5), (3,1), (5,1), (7,1), (19,1), (173,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_173

theorem prime_31397 : Nat.Prime 31397 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (47,1), (167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_167

theorem prime_2141 : Nat.Prime 2141 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_107

theorem prime_11113 : Nat.Prime 11113 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (463,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_463

end OMA.TenPrimes
