import Pratt

namespace OMA.FermatPrimes

theorem prime_3 : Nat.Prime 3 := by decide +kernel

theorem prime_5 : Nat.Prime 5 := by decide +kernel

theorem prime_7 : Nat.Prime 7 := by decide +kernel

theorem prime_29 : Nat.Prime 29 := by decide +kernel

theorem prime_41 : Nat.Prime 41 := by decide +kernel

theorem prime_47 : Nat.Prime 47 := by decide +kernel

theorem prime_101 : Nat.Prime 101 := by decide +kernel

theorem prime_137 : Nat.Prime 137 := by decide +kernel

theorem prime_163 : Nat.Prime 163 := by decide +kernel

theorem prime_2 : Nat.Prime 2 := by decide +kernel

theorem prime_281 : Nat.Prime 281 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_17 : Nat.Prime 17 := by decide +kernel

theorem prime_307 : Nat.Prime 307 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_79 : Nat.Prime 79 := by decide +kernel

theorem prime_317 : Nat.Prime 317 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (79,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_79

theorem prime_613 : Nat.Prime 613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_53 : Nat.Prime 53 := by decide +kernel

theorem prime_743 : Nat.Prime 743 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (53,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_53

theorem prime_97 : Nat.Prime 97 := by decide +kernel

theorem prime_1553 : Nat.Prime 1553 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (97,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_97

theorem prime_103 : Nat.Prime 103 := by decide +kernel

theorem prime_3709 : Nat.Prime 3709 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_13 : Nat.Prime 13 := by decide +kernel

theorem prime_23 : Nat.Prime 23 := by decide +kernel

theorem prime_599 : Nat.Prime 599 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (13,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_23

theorem prime_4793 : Nat.Prime 4793 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (599,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_599

theorem prime_6211 : Nat.Prime 6211 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (5,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

theorem prime_7417 : Nat.Prime 7417 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

theorem prime_61 : Nat.Prime 61 := by decide +kernel

theorem prime_73 : Nat.Prime 73 := by decide +kernel

theorem prime_293 : Nat.Prime 293 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_73

theorem prime_35747 : Nat.Prime 35747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (61,1), (293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_293

theorem prime_114689 : Nat.Prime 114689 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,14), (7,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_7

theorem prime_163841 : Nat.Prime 163841 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,15), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5

theorem prime_11777 : Nat.Prime 11777 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_23

theorem prime_235541 : Nat.Prime 235541 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (11777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11777

theorem prime_319489 : Nat.Prime 319489 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,13), (3,1), (13,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

theorem prime_786433 : Nat.Prime 786433 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,18), (3,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_43 : Nat.Prime 43 := by decide +kernel

theorem prime_11272193 : Nat.Prime 11272193 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,18), (43,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_43

theorem prime_26214401 : Nat.Prime 26214401 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,20), (5,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_5

theorem prime_31 : Nat.Prime 31 := by decide +kernel

theorem prime_19 : Nat.Prime 19 := by decide +kernel

theorem prime_127 : Nat.Prime 127 := by decide +kernel

theorem prime_14479 : Nat.Prime 14479 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (19,1), (127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_127

theorem prime_144791 : Nat.Prime 144791 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (14479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_14479

theorem prime_53862253 : Nat.Prime 53862253 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (31,1), (144791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_144791

theorem prime_181 : Nat.Prime 181 := by decide +kernel

theorem prime_1087 : Nat.Prime 1087 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_181

theorem prime_124665857 : Nat.Prime 124665857 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,14), (7,1), (1087,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1087

theorem prime_409993217 : Nat.Prime 409993217 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,20), (17,1), (23,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_23

theorem prime_11 : Nat.Prime 11 := by decide +kernel

theorem prime_715128833 : Nat.Prime 715128833 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,21), (11,1), (31,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31

theorem prime_2717908993 : Nat.Prime 2717908993 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,25), (3,4)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_10410262529 : Nat.Prime 10410262529 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,23), (17,1), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_73

theorem prime_271 : Nat.Prime 271 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_4337 : Nat.Prime 4337 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_271

theorem prime_59 : Nat.Prime 59 := by decide +kernel

theorem prime_10739 : Nat.Prime 10739 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (7,1), (13,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_59

theorem prime_11923211009 : Nat.Prime 11923211009 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (4337,1), (10739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4337
  · exact prime_10739

theorem prime_66035122177 : Nat.Prime 66035122177 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,29), (3,1), (41,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41

theorem prime_919 : Nat.Prime 919 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,3), (17,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_1048573 : Nat.Prime 1048573 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (7,1), (19,1), (73,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_73

theorem prime_121418461963 : Nat.Prime 121418461963 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (7,1), (919,1), (1048573,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_919
  · exact prime_1048573

theorem prime_39582418599937 : Nat.Prime 39582418599937 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,42), (3,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_79164837199873 : Nat.Prime 79164837199873 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,43), (3,2)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_474989023199233 : Nat.Prime 474989023199233 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,44), (3,3)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact prime_2
  · exact prime_3

theorem prime_762236435955713 : Nat.Prime 762236435955713 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,38), (47,1), (59,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_59

theorem prime_541 : Nat.Prime 541 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (5,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_342625415401046017 : Nat.Prime 342625415401046017 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,46), (3,2), (541,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_541

end OMA.FermatPrimes
