import CunninghamPrimes

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_227 : Nat.Prime 227 := by decide +kernel

theorem prime_317 : Nat.Prime 317 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_79

theorem prime_401 : Nat.Prime 401 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5

theorem prime_457 : Nat.Prime 457 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19

theorem prime_461 : Nat.Prime 461 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_467 : Nat.Prime 467 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_233

theorem prime_541 : Nat.Prime 541 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5

theorem prime_563 : Nat.Prime 563 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_281

theorem prime_571 : Nat.Prime 571 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19

theorem prime_587 : Nat.Prime 587 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_293

theorem prime_613 : Nat.Prime 613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_643 : Nat.Prime 643 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,1), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_107

theorem prime_653 : Nat.Prime 653 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_163

theorem prime_659 : Nat.Prime 659 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_47

theorem prime_661 : Nat.Prime 661 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_701 : Nat.Prime 701 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_709 : Nat.Prime 709 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_739 : Nat.Prime 739 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41

theorem prime_787 : Nat.Prime 787 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_131

theorem prime_809 : Nat.Prime 809 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_101

theorem prime_811 : Nat.Prime 811 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,4), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5

theorem prime_853 : Nat.Prime 853 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71

theorem prime_857 : Nat.Prime 857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (107,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_107

theorem prime_883 : Nat.Prime 883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (7,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_151 : Nat.Prime 151 := by decide +kernel

theorem prime_947 : Nat.Prime 947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_43

theorem prime_971 : Nat.Prime 971 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_97

theorem prime_977 : Nat.Prime 977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_61

theorem prime_997 : Nat.Prime 997 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_83

theorem prime_1009 : Nat.Prime 1009 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,2), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_1013 : Nat.Prime 1013 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (11,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_1061 : Nat.Prime 1061 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_53

theorem prime_1069 : Nat.Prime 1069 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_89

theorem prime_1097 : Nat.Prime 1097 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (137,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_137

theorem prime_1117 : Nat.Prime 1117 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31

theorem prime_1123 : Nat.Prime 1123 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_1129 : Nat.Prime 1129 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47

theorem prime_1153 : Nat.Prime 1153 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3

theorem prime_1171 : Nat.Prime 1171 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_1187 : Nat.Prime 1187 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (593,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_593

theorem prime_1193 : Nat.Prime 1193 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_149

theorem prime_1201 : Nat.Prime 1201 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5

theorem prime_1213 : Nat.Prime 1213 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101

theorem prime_1229 : Nat.Prime 1229 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_307

theorem prime_1249 : Nat.Prime 1249 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_1277 : Nat.Prime 1277 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (11,1), (29,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_29

theorem prime_1283 : Nat.Prime 1283 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_641

theorem prime_1297 : Nat.Prime 1297 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,4), (3,4)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3

theorem prime_1321 : Nat.Prime 1321 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (5,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_1361 : Nat.Prime 1361 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_1409 : Nat.Prime 1409 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_1429 : Nat.Prime 1429 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (7,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_1453 : Nat.Prime 1453 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (11,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_1493 : Nat.Prime 1493 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (373,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_373

theorem prime_1523 : Nat.Prime 1523 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_761

theorem prime_1571 : Nat.Prime 1571 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_157

theorem prime_1579 : Nat.Prime 1579 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (263,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_263

theorem prime_1597 : Nat.Prime 1597 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (3,1), (7,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_19

theorem prime_1601 : Nat.Prime 1601 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5

theorem prime_1627 : Nat.Prime 1627 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_271

theorem prime_1657 : Nat.Prime 1657 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,2), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_1667 : Nat.Prime 1667 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,2), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_1669 : Nat.Prime 1669 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_139

theorem prime_1697 : Nat.Prime 1697 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_53

theorem prime_1709 : Nat.Prime 1709 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (61,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_61

theorem prime_1733 : Nat.Prime 1733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_433

theorem prime_1753 : Nat.Prime 1753 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_73

theorem prime_1811 : Nat.Prime 1811 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_181

theorem prime_311 : Nat.Prime 311 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (5,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_31

theorem prime_1889 : Nat.Prime 1889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_1901 : Nat.Prime 1901 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19

theorem prime_1933 : Nat.Prime 1933 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_2003 : Nat.Prime 2003 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (11,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_2081 : Nat.Prime 2081 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_2179 : Nat.Prime 2179 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (11,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_2251 : Nat.Prime 2251 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (5,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5

theorem prime_2273 : Nat.Prime 2273 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (71,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_71

theorem prime_2281 : Nat.Prime 2281 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (19,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19

theorem prime_2341 : Nat.Prime 2341 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,2), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_2377 : Nat.Prime 2377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_2393 : Nat.Prime 2393 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_2411 : Nat.Prime 2411 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_241

theorem prime_2521 : Nat.Prime 2521 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,2), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_2609 : Nat.Prime 2609 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (163,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_163

theorem prime_2657 : Nat.Prime 2657 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (83,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_83

theorem prime_2689 : Nat.Prime 2689 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,7), (3,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_2713 : Nat.Prime 2713 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_113

theorem prime_2731 : Nat.Prime 2731 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_2749 : Nat.Prime 2749 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_229

theorem prime_2833 : Nat.Prime 2833 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_2857 : Nat.Prime 2857 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (7,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_2897 : Nat.Prime 2897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_181

theorem prime_2917 : Nat.Prime 2917 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,6)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3

theorem prime_2971 : Nat.Prime 2971 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,3), (5,1), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_3049 : Nat.Prime 3049 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_127

theorem prime_3061 : Nat.Prime 3061 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (5,1), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_3121 : Nat.Prime 3121 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (5,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_3137 : Nat.Prime 3137 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_3163 : Nat.Prime 3163 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_31

theorem prime_3169 : Nat.Prime 3169 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_3217 : Nat.Prime 3217 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (67,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_67

theorem prime_3221 : Nat.Prime 3221 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (5,1), (7,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_3229 : Nat.Prime 3229 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_269

theorem prime_3259 : Nat.Prime 3259 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_181

theorem prime_3301 : Nat.Prime 3301 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,2), (11,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_3329 : Nat.Prime 3329 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13

theorem prime_3331 : Nat.Prime 3331 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (5,1), (37,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37

theorem prime_3361 : Nat.Prime 3361 := by
  apply OMA.Pratt.verify (g := 22) (fs := [(2,5), (3,1), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7

theorem prime_3373 : Nat.Prime 3373 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_281

theorem prime_3389 : Nat.Prime 3389 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (11,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11

theorem prime_3541 : Nat.Prime 3541 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,1), (5,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_59

theorem prime_3617 : Nat.Prime 3617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_113

theorem prime_3673 : Nat.Prime 3673 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17

theorem prime_3739 : Nat.Prime 3739 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (7,1), (89,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_89

theorem prime_3761 : Nat.Prime 3761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (47,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47

theorem prime_3769 : Nat.Prime 3769 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_157

theorem prime_479 : Nat.Prime 479 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_239

theorem prime_3889 : Nat.Prime 3889 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,5)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3

theorem prime_4049 : Nat.Prime 4049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (11,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_23

theorem prime_4051 : Nat.Prime 4051 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,4), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5

end OMA.TenPrimes
