import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3
import PrimeLevel0Part4
import PrimeLevel0Part5

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_148711 : Nat.Prime 148711 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,1), (5,1), (4957,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_4957

theorem prime_168434085820849 : Nat.Prime 168434085820849 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (101,1), (137,1), (15661,1), (16193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_15661
  · exact prime_16193

theorem prime_65831 : Nat.Prime 65831 := by
  apply OMA.Pratt.verify (g := 31) (fs := [(2,1), (5,1), (29,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_227

theorem prime_21031 : Nat.Prime 21031 := by
  apply OMA.Pratt.verify (g := 12) (fs := [(2,1), (3,1), (5,1), (701,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_701

theorem prime_81197 : Nat.Prime 81197 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (53,1), (383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_383

theorem prime_1017193 : Nat.Prime 1017193 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,3), (3,1), (11,1), (3853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_3853

theorem prime_616387 : Nat.Prime 616387 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (17,1), (6043,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_6043

theorem prime_23339 : Nat.Prime 23339 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (1667,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1667

theorem prime_67741 : Nat.Prime 67741 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (1129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1129

theorem prime_762394321774681 : Nat.Prime 762394321774681 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,3), (3,1), (5,1), (7,2), (47,1), (1667,1), (1654889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_1667
  · exact prime_1654889

theorem prime_16619 : Nat.Prime 16619 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (1187,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1187

theorem prime_964094242760707 : Nat.Prime 964094242760707 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (29,1), (337,1), (8389,1), (1959883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_337
  · exact prime_8389
  · exact prime_1959883

theorem prime_3139258129883 : Nat.Prime 3139258129883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (2411,1), (3673,1), (25321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_2411
  · exact prime_3673
  · exact prime_25321

theorem prime_12809 : Nat.Prime 12809 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1601

theorem prime_15625216421 : Nat.Prime 15625216421 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (11,2), (107,1), (60343,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_107
  · exact prime_60343

theorem prime_85962563 : Nat.Prime 85962563 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,2), (877169,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_877169

theorem prime_3117211 : Nat.Prime 3117211 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (29,1), (3583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_3583

theorem prime_2280659653 : Nat.Prime 2280659653 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,4), (991,1), (7103,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_991
  · exact prime_7103

theorem prime_191677 : Nat.Prime 191677 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (15973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_15973

theorem prime_73939 : Nat.Prime 73939 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (12323,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_12323

theorem prime_659063 : Nat.Prime 659063 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (229,1), (1439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_1439

theorem prime_26417693 : Nat.Prime 26417693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (89,1), (10601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_89
  · exact prime_10601

theorem prime_14050339 : Nat.Prime 14050339 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (223,1), (10501,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_223
  · exact prime_10501

theorem prime_2226767 : Nat.Prime 2226767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (47,1), (23689,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_23689

theorem prime_5153543358319177 : Nat.Prime 5153543358319177 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (37,1), (199,1), (11719,1), (2488567,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_199
  · exact prime_11719
  · exact prime_2488567

theorem prime_22850839129 : Nat.Prime 22850839129 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (13,1), (2333,1), (31393,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_2333
  · exact prime_31393

theorem prime_5947603221397891 : Nat.Prime 5947603221397891 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (5,1), (13,2), (31,1), (113,1), (149,1), (2247541,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_113
  · exact OMA.CunninghamPrimes.prime_149
  · exact prime_2247541

theorem prime_3494467 : Nat.Prime 3494467 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (83,1), (2339,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_2339

theorem prime_219474210311 : Nat.Prime 219474210311 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (23,1), (7649,1), (124753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_7649
  · exact prime_124753

theorem prime_1966091333 : Nat.Prime 1966091333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (883,1), (556651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_883
  · exact prime_556651

theorem prime_4799 : Nat.Prime 4799 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (2399,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2399

theorem prime_1438370047 : Nat.Prime 1438370047 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (47,1), (233,1), (7297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_233
  · exact prime_7297

theorem prime_70009 : Nat.Prime 70009 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,3), (3,1), (2917,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_2917

theorem prime_15524635883992211 : Nat.Prime 15524635883992211 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (71,1), (139,1), (653,1), (240899053,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_653
  · exact prime_240899053

theorem prime_44272187 : Nat.Prime 44272187 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,2), (271,1), (1667,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_271
  · exact prime_1667

theorem prime_2369303 : Nat.Prime 2369303 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (13,1), (91127,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_91127

theorem prime_112756658491 : Nat.Prime 112756658491 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (7,1), (178978823,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_178978823

theorem prime_919129 : Nat.Prime 919129 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (7,1), (5471,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_5471

theorem prime_108893 : Nat.Prime 108893 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (3889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_3889

theorem prime_71901637 : Nat.Prime 71901637 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (17,1), (352459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_352459

theorem prime_6876131 : Nat.Prime 6876131 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (43,1), (15991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_15991

theorem prime_284561 : Nat.Prime 284561 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (3557,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_3557

theorem prime_113021 : Nat.Prime 113021 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (5651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_5651

theorem prime_69463 : Nat.Prime 69463 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (17,1), (227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_227

theorem prime_3733 : Nat.Prime 3733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_311

theorem prime_417021233 : Nat.Prime 417021233 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (479,1), (54413,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_479
  · exact prime_54413

theorem prime_43464340002838801 : Nat.Prime 43464340002838801 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,4), (3,1), (5,2), (193,1), (401,1), (3607,1), (129749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_193
  · exact prime_401
  · exact prime_3607
  · exact prime_129749

theorem prime_799573 : Nat.Prime 799573 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (23,1), (2897,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_2897

theorem prime_60193061 : Nat.Prime 60193061 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (659,1), (4567,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_659
  · exact prime_4567

theorem prime_446424961 : Nat.Prime 446424961 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,7), (3,1), (5,1), (232513,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_232513

theorem prime_5623 : Nat.Prime 5623 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (937,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_937

theorem prime_671261 : Nat.Prime 671261 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (33563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_33563

theorem prime_17336909 : Nat.Prime 17336909 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (467,1), (9281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_467
  · exact prime_9281

theorem prime_7027 : Nat.Prime 7027 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (1171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1171

theorem prime_595481 : Nat.Prime 595481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (14887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_14887

theorem prime_141912771239 : Nat.Prime 141912771239 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (7,1), (503,1), (1049,1), (19211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_503
  · exact OMA.CunninghamPrimes.prime_1049
  · exact prime_19211

theorem prime_57308971 : Nat.Prime 57308971 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (5,1), (79,1), (24181,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_24181

theorem prime_430089224920139 : Nat.Prime 430089224920139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (239,1), (367,1), (373,1), (938983,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_239
  · exact OMA.CunninghamPrimes.prime_367
  · exact OMA.CunninghamPrimes.prime_373
  · exact prime_938983

theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (151,1), (331,1), (1321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem prime_27050332021 : Nat.Prime 27050332021 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (1217,1), (370451,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_1217
  · exact prime_370451

theorem prime_398731 : Nat.Prime 398731 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (13291,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_13291

theorem prime_129629 : Nat.Prime 129629 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (23,1), (1409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_1409

theorem prime_17903 : Nat.Prime 17903 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (8951,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_8951

theorem prime_1406441 : Nat.Prime 1406441 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (5,1), (7,1), (5023,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_5023

theorem prime_59957 : Nat.Prime 59957 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,1), (1153,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_1153

theorem prime_2489947 : Nat.Prime 2489947 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (414991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_414991

theorem prime_7638497 : Nat.Prime 7638497 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (238703,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_238703

theorem prime_331921 : Nat.Prime 331921 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,2), (5,1), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_461

theorem prime_4651012967 : Nat.Prime 4651012967 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (17,1), (3943,1), (34693,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_3943
  · exact prime_34693

theorem prime_177679 : Nat.Prime 177679 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (9871,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_9871

theorem prime_269623 : Nat.Prime 269623 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,3), (4993,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_4993

theorem prime_6055759 : Nat.Prime 6055759 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (101,1), (3331,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_3331

theorem prime_181685263 : Nat.Prime 181685263 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (11,1), (1439,1), (1913,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_1439
  · exact OMA.CunninghamPrimes.prime_1913

theorem prime_3543791 : Nat.Prime 3543791 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (389,1), (911,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_389
  · exact prime_911

theorem prime_696395491240307 : Nat.Prime 696395491240307 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (13,1), (743,1), (2333,1), (1404709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_743
  · exact OMA.CunninghamPrimes.prime_2333
  · exact prime_1404709

theorem prime_5419573 : Nat.Prime 5419573 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (71,1), (6361,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_6361

theorem prime_50326799 : Nat.Prime 50326799 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (127,1), (347,1), (571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_127
  · exact OMA.CunninghamPrimes.prime_347
  · exact prime_571

theorem prime_554887 : Nat.Prime 554887 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (29,1), (1063,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_1063

theorem prime_232819 : Nat.Prime 232819 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (38803,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_38803

theorem prime_59898367 : Nat.Prime 59898367 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,4), (11,1), (33613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_33613

theorem prime_27617 : Nat.Prime 27617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_863

theorem prime_14423 : Nat.Prime 14423 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_7211

theorem prime_243011 : Nat.Prime 243011 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (19,1), (1279,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_1279

theorem prime_1823 : Nat.Prime 1823 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (911,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_911

theorem prime_147192338057 : Nat.Prime 147192338057 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (23,1), (29,2), (67,1), (14197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_67
  · exact prime_14197

theorem prime_114281 : Nat.Prime 114281 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (5,1), (2857,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_2857

theorem prime_63467 : Nat.Prime 63467 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (2441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_2441

theorem prime_209333 : Nat.Prime 209333 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (59,1), (887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_887

theorem prime_2643581 : Nat.Prime 2643581 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (131,1), (1009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_1009

theorem prime_9467 : Nat.Prime 9467 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (4733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_4733

theorem prime_30299089 : Nat.Prime 30299089 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,4), (3,1), (73,1), (8647,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_8647

theorem prime_128831 : Nat.Prime 128831 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (5,1), (13,1), (991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_991

theorem prime_143162553165560959297 : Nat.Prime 143162553165560959297 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,6), (3,1), (7,2), (17,1), (43,1), (109,1), (347,1), (14197,1), (38767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_109
  · exact OMA.CunninghamPrimes.prime_347
  · exact prime_14197
  · exact OMA.CunninghamPrimes.prime_38767

theorem prime_24263377 : Nat.Prime 24263377 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (499,1), (1013,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_499
  · exact prime_1013

theorem prime_295769 : Nat.Prime 295769 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (11,1), (3361,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_3361

theorem prime_510157 : Nat.Prime 510157 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (37,1), (383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_383

theorem prime_118976482747 : Nat.Prime 118976482747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,4), (11,1), (1049,1), (63647,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_1049
  · exact prime_63647

theorem prime_84117964942685231 : Nat.Prime 84117964942685231 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (5,1), (23,1), (293,1), (585341,1), (2132477,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_293
  · exact prime_585341
  · exact prime_2132477

theorem prime_883423 : Nat.Prime 883423 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (17,1), (2887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_2887

theorem prime_144659 : Nat.Prime 144659 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (151,1), (479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_151
  · exact prime_479

theorem prime_133628359 : Nat.Prime 133628359 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (22271393,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_22271393

theorem prime_12195251 : Nat.Prime 12195251 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,3), (48781,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_48781

theorem prime_464843191 : Nat.Prime 464843191 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (5,1), (7,1), (1409,1), (1571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1409
  · exact prime_1571

theorem prime_1780051652040095043377 : Nat.Prime 1780051652040095043377 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (13,2), (53,2), (59,1), (331,1), (6299,1), (1905121,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_53
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_331
  · exact prime_6299
  · exact prime_1905121

theorem prime_427877 : Nat.Prime 427877 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (41,1), (2609,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_2609

theorem prime_6030677 : Nat.Prime 6030677 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (73,1), (1087,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_1087

theorem prime_4823268305113 : Nat.Prime 4823268305113 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,3), (29,1), (47,1), (241,1), (67979,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_67979

theorem prime_9491737 : Nat.Prime 9491737 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (131,1), (3019,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_3019

theorem prime_9883567 : Nat.Prime 9883567 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (7,1), (11,1), (2377,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_2377

theorem prime_3288416281349499632641 : Nat.Prime 3288416281349499632641 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,10), (3,1), (5,1), (7,1), (11,1), (37,1), (71,1), (223,1), (337,1), (14083481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_223
  · exact OMA.CunninghamPrimes.prime_337
  · exact prime_14083481

theorem prime_92657 : Nat.Prime 92657 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_5791

theorem prime_44569559777 : Nat.Prime 44569559777 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (19,1), (10472171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_10472171

theorem prime_1049450347964387 : Nat.Prime 1049450347964387 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (362953,1), (1445711081,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_362953
  · exact prime_1445711081

theorem prime_10280113 : Nat.Prime 10280113 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,4), (3,1), (79,1), (2711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_2711

theorem prime_5302306226370307681801 : Nat.Prime 5302306226370307681801 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,3), (5,2), (7,1), (13,1), (37,1), (73,1), (109,1), (36650387593,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_36650387593

theorem prime_419527 : Nat.Prime 419527 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,3), (17,1), (457,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_457

theorem prime_1031235332563 : Nat.Prime 1031235332563 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,4), (41,1), (509,1), (305029,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_509
  · exact prime_305029

theorem prime_14303 : Nat.Prime 14303 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7151,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_7151

theorem prime_503227 : Nat.Prime 503227 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (9319,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_9319

theorem prime_10313 : Nat.Prime 10313 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1289,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1289

end OMA.TenPrimes
