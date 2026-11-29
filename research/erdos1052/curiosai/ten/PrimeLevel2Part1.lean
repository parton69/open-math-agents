import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part3
import PrimeLevel0Part4
import PrimeLevel0Part5
import PrimeLevel1Part0
import PrimeLevel1Part1
import PrimeLevel1Part2
import PrimeLevel1Part3

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_105856693 : Nat.Prime 105856693 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (31,1), (284561,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_284561

theorem prime_32983076027612611 : Nat.Prime 32983076027612611 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,1), (3,2), (5,1), (421,1), (113021,1), (7702069,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_421
  · exact prime_113021
  · exact prime_7702069

theorem prime_8752339 : Nat.Prime 8752339 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (69463,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_69463

theorem prime_43195464658778477 : Nat.Prime 43195464658778477 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (11,1), (263,1), (8951,1), (417021233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_8951
  · exact prime_417021233

theorem prime_96076791871613611 : Nat.Prime 96076791871613611 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (3,1), (5,1), (29,1), (43,1), (59,1), (113,1), (127,1), (3033169,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_113
  · exact OMA.CunninghamPrimes.prime_127
  · exact prime_3033169

theorem prime_105498212027592977 : Nat.Prime 105498212027592977 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (137,1), (799573,1), (60193061,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_799573
  · exact prime_60193061

theorem prime_115417966565804897 : Nat.Prime 115417966565804897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (7,1), (271,1), (4259,1), (446424961,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_271
  · exact OMA.CunninghamPrimes.prime_4259
  · exact prime_446424961

theorem prime_66281653663 : Nat.Prime 66281653663 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (2351,1), (671261,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_2351
  · exact prime_671261

theorem prime_428895600365702401 : Nat.Prime 428895600365702401 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,8), (3,1), (5,2), (7,1), (23,1), (53,1), (151,1), (17336909,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_151
  · exact prime_17336909

theorem prime_28109 : Nat.Prime 28109 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_7027

theorem prime_5545439 : Nat.Prime 5545439 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (23,1), (29,1), (4157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_4157

theorem prime_1412480933 : Nat.Prime 1412480933 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (593,1), (595481,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_593
  · exact prime_595481

theorem prime_76632896469061 : Nat.Prime 76632896469061 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (5,1), (141912771239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_141912771239

theorem prime_578189648968825099 : Nat.Prime 578189648968825099 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (31,1), (3190699,1), (57308971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_3190699
  · exact prime_57308971

theorem prime_715668470267111297 : Nat.Prime 715668470267111297 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (13,1), (430089224920139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_430089224920139

theorem prime_1100876018364883721 : Nat.Prime 1100876018364883721 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (17,1), (97,1), (617,1), (27050332021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_97
  · exact OMA.CunninghamPrimes.prime_617
  · exact prime_27050332021

theorem prime_3987311 : Nat.Prime 3987311 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (398731,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_398731

theorem prime_11925869 : Nat.Prime 11925869 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (23,1), (129629,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_129629

theorem prime_2812883 : Nat.Prime 2812883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1406441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1406441

theorem prime_88114244437 : Nat.Prime 88114244437 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (983,1), (2489947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_983
  · exact prime_2489947

theorem prime_3399426377632056001 : Nat.Prime 3399426377632056001 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,1), (5,3), (17,1), (43,1), (25367,1), (7638497,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_25367
  · exact prime_7638497

theorem prime_4810716907835700161 : Nat.Prime 4810716907835700161 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (13,1), (47,1), (97,1), (331921,1), (764209,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_331921
  · exact prime_764209

theorem prime_4929910764223610387 : Nat.Prime 4929910764223610387 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (13,2), (31,1), (101161,1), (4651012967,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_101161
  · exact prime_4651012967

theorem prime_21321481 : Nat.Prime 21321481 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (177679,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_177679

theorem prime_2655094158137 : Nat.Prime 2655094158137 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,2), (25121,1), (269623,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_25121
  · exact prime_269623

theorem prime_9633758284523287289 : Nat.Prime 9633758284523287289 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (11,2), (193,1), (691,1), (12323,1), (6055759,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_193
  · exact OMA.CunninghamPrimes.prime_691
  · exact prime_12323
  · exact prime_6055759

theorem prime_8000328870943 : Nat.Prime 8000328870943 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (41,1), (179,1), (181685263,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_181685263

theorem prime_13119770765051463547 : Nat.Prime 13119770765051463547 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,6), (11,1), (73,1), (587,1), (5387,1), (3543791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_587
  · exact prime_5387
  · exact prime_3543791

theorem prime_4919 : Nat.Prime 4919 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (2459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2459

theorem prime_15576974348063186977 : Nat.Prime 15576974348063186977 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (233,1), (696395491240307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_233
  · exact prime_696395491240307

theorem prime_17795830908608814443 : Nat.Prime 17795830908608814443 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (17,1), (19,1), (101,1), (5419573,1), (50326799,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_5419573
  · exact prime_50326799

theorem prime_44701249 : Nat.Prime 44701249 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,1), (232819,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_232819

theorem prime_2755324883 : Nat.Prime 2755324883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (59898367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_59898367

theorem prime_55138831819 : Nat.Prime 55138831819 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,2), (6791,1), (27617,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_6791
  · exact prime_27617

theorem prime_86539 : Nat.Prime 86539 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (14423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_14423

theorem prime_6127123340939 : Nat.Prime 6127123340939 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (229,1), (55051,1), (243011,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_55051
  · exact prime_243011

theorem prime_26032885845392093851 : Nat.Prime 26032885845392093851 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,2), (5,2), (7,2), (13,1), (617,1), (147192338057,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_617
  · exact prime_147192338057

theorem prime_10285291 : Nat.Prime 10285291 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (114281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_114281

theorem prime_4932274439 : Nat.Prime 4932274439 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,2), (13,1), (61,1), (63467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_61
  · exact prime_63467

theorem prime_31722973 : Nat.Prime 31722973 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (2643581,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_2643581

theorem prime_5272041487 : Nat.Prime 5272041487 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (29,1), (30299089,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_30299089

theorem prime_5078518021 : Nat.Prime 5078518021 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,3), (5,1), (73,1), (128831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_128831

theorem prime_5095309171 : Nat.Prime 5095309171 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (7,1), (24263377,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_24263377

theorem prime_2908227372377843 : Nat.Prime 2908227372377843 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (419,1), (295769,1), (510157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_419
  · exact prime_295769
  · exact prime_510157

theorem prime_210708825063558235331 : Nat.Prime 210708825063558235331 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,2), (61,1), (193,1), (307,1), (118976482747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_193
  · exact OMA.CunninghamPrimes.prime_307
  · exact prime_118976482747

theorem prime_308544695409769427309 : Nat.Prime 308544695409769427309 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (131,1), (84117964942685231,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_84117964942685231

theorem prime_35336921 : Nat.Prime 35336921 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (883423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_883423

theorem prime_3550221179 : Nat.Prime 3550221179 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (1753,1), (144659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_1753
  · exact prime_144659

theorem prime_39525665051893 : Nat.Prime 39525665051893 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (157,2), (133628359,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_157
  · exact prime_133628359

theorem prime_4536633373 : Nat.Prime 4536633373 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (31,1), (12195251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_12195251

theorem prime_8367177439 : Nat.Prime 8367177439 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (464843191,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_464843191

theorem prime_85596630163086389 : Nat.Prime 85596630163086389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (8293,1), (427877,1), (6030677,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_8293
  · exact prime_427877
  · exact prime_6030677

theorem prime_2502960808606492609801 : Nat.Prime 2502960808606492609801 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,4), (5,2), (103,1), (311,1), (4823268305113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_311
  · exact prime_4823268305113

theorem prime_3154069493397876555121 : Nat.Prime 3154069493397876555121 := by
  apply OMA.Pratt.verify (g := 29) (fs := [(2,4), (3,1), (5,1), (17,1), (53,1), (461,1), (829,1), (4021,1), (9491737,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_461
  · exact OMA.CunninghamPrimes.prime_829
  · exact prime_4021
  · exact prime_9491737

theorem prime_140111 : Nat.Prime 140111 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (14011,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_14011

theorem prime_15751691 : Nat.Prime 15751691 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (17,1), (92657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_92657

theorem prime_13109690312806781 : Nat.Prime 13109690312806781 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (7,1), (11,1), (191,1), (44569559777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_191
  · exact prime_44569559777

theorem prime_4373689270176379261201 : Nat.Prime 4373689270176379261201 := by
  apply OMA.Pratt.verify (g := 31) (fs := [(2,4), (3,1), (5,2), (23,1), (151,1), (1049450347964387,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_151
  · exact prime_1049450347964387

theorem prime_170464833767 : Nat.Prime 170464833767 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (8291,1), (10280113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_8291
  · exact prime_10280113

theorem prime_1864388056649 : Nat.Prime 1864388056649 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,2), (19,1), (173,1), (419527,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_173
  · exact prime_419527

theorem prime_1371542992308791 : Nat.Prime 1371542992308791 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (5,1), (7,1), (19,1), (1031235332563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_1031235332563

theorem prime_47303339 : Nat.Prime 47303339 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (47,1), (503227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_503227

theorem prime_30544403 : Nat.Prime 30544403 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (7,1), (79,1), (27617,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_27617

theorem prime_694786811 : Nat.Prime 694786811 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (6737,1), (10313,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_6737
  · exact prime_10313

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (59,1), (41771,1), (69439,1), (231388057,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_41771
  · exact prime_69439
  · exact prime_231388057

theorem prime_170045429328301 : Nat.Prime 170045429328301 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (3,1), (5,2), (43,1), (7927,1), (1662901,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_7927
  · exact prime_1662901

theorem prime_332781217 : Nat.Prime 332781217 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (3466471,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_3466471

theorem prime_76834966209858049526107 : Nat.Prime 76834966209858049526107 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (463,1), (643303,1), (42994320196759,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_463
  · exact prime_643303
  · exact prime_42994320196759

theorem prime_14822881313892979 : Nat.Prime 14822881313892979 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (239,1), (460111,1), (22465747,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_239
  · exact prime_460111
  · exact prime_22465747

theorem prime_654047 : Nat.Prime 654047 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (327023,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_327023

theorem prime_15317422639 : Nat.Prime 15317422639 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (7,2), (52100077,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_52100077

theorem prime_255944062723386721566481 : Nat.Prime 255944062723386721566481 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,4), (3,1), (5,1), (13,1), (263,1), (311913891395372333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_311913891395372333

theorem prime_454907 : Nat.Prime 454907 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (227453,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_227453

theorem prime_14975479597951 : Nat.Prime 14975479597951 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (5,2), (41,1), (11779,1), (68909,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_11779
  · exact prime_68909

theorem prime_369054083513 : Nat.Prime 369054083513 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (17,1), (643,1), (4220269,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_643
  · exact prime_4220269

theorem prime_28278487 : Nat.Prime 28278487 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (1571027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1571027

theorem prime_94747 : Nat.Prime 94747 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (15791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_15791

theorem prime_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (17,1), (173,1), (22541,1), (110491,1), (28046273581,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_173
  · exact prime_22541
  · exact prime_110491
  · exact prime_28046273581

theorem prime_735019 : Nat.Prime 735019 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (122503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_122503

theorem prime_4106600808733 : Nat.Prime 4106600808733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (1237,1), (92216851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_1237
  · exact prime_92216851

theorem prime_269437148327 : Nat.Prime 269437148327 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (14639,1), (9202717,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_14639
  · exact prime_9202717

theorem prime_4850484222084371979240001 : Nat.Prime 4850484222084371979240001 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,6), (3,1), (5,4), (11,2), (23,1), (269,1), (53993112525601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_269
  · exact prime_53993112525601

theorem prime_1002640523 : Nat.Prime 1002640523 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (103,1), (374399,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_374399

theorem prime_405659 : Nat.Prime 405659 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (18439,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_18439

theorem prime_835902580577269297 : Nat.Prime 835902580577269297 := by
  apply OMA.Pratt.verify (g := 35) (fs := [(2,4), (3,1), (7,1), (13,1), (4339613,1), (44098319,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_4339613
  · exact prime_44098319

theorem prime_504211133 : Nat.Prime 504211133 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (19,1), (6634357,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_6634357

theorem prime_1339627 : Nat.Prime 1339627 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (29,1), (7699,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_7699

theorem prime_1196539590011 : Nat.Prime 1196539590011 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (119653959001,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_119653959001

theorem prime_80181854738775471107692957 : Nat.Prime 80181854738775471107692957 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (17,1), (263,1), (8505943,1), (175698362523421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_8505943
  · exact prime_175698362523421

theorem prime_1666320843396883 : Nat.Prime 1666320843396883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (37,1), (79,1), (95012022089,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_95012022089

theorem prime_59392031 : Nat.Prime 59392031 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,1), (5,1), (37,1), (43,1), (3733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_3733

theorem prime_2358879434302210717 : Nat.Prime 2358879434302210717 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (3,1), (13,1), (19,1), (79,1), (199,1), (210011,1), (241049,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_79
  · exact OMA.CunninghamPrimes.prime_199
  · exact prime_210011
  · exact prime_241049

theorem prime_280768783 : Nat.Prime 280768783 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (7,1), (6684971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_6684971

theorem prime_124486553 : Nat.Prime 124486553 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (523,1), (29753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_523
  · exact prime_29753

theorem prime_113515231 : Nat.Prime 113515231 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (5,1), (107,1), (35363,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_107
  · exact prime_35363

theorem prime_726989 : Nat.Prime 726989 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (10691,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_10691

theorem prime_141257 : Nat.Prime 141257 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (17657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_17657

theorem prime_504937 : Nat.Prime 504937 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (7013,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_7013

theorem prime_1080210017 : Nat.Prime 1080210017 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (33756563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_33756563

theorem prime_813402229 : Nat.Prime 813402229 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (37,1), (1831987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_1831987

theorem prime_152208997 : Nat.Prime 152208997 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (12684083,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_12684083

theorem prime_4565795412500725128240734773 : Nat.Prime 4565795412500725128240734773 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (23,1), (227,1), (406349,1), (25620303658769977,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_227
  · exact prime_406349
  · exact prime_25620303658769977

theorem prime_858540241581349863214463 : Nat.Prime 858540241581349863214463 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (631,1), (6343,1), (4897927,1), (3128212463,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_631
  · exact prime_6343
  · exact prime_4897927
  · exact prime_3128212463

theorem prime_98292157027 : Nat.Prime 98292157027 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (1777,1), (1316989,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_1777
  · exact prime_1316989

theorem prime_86124003836379527 : Nat.Prime 86124003836379527 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (4493,1), (1117889,1), (8573519,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_4493
  · exact prime_1117889
  · exact prime_8573519

theorem prime_192118351 : Nat.Prime 192118351 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (1280789,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1280789

theorem prime_393728388727 : Nat.Prime 393728388727 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (65621398121,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_65621398121

theorem prime_212292779 : Nat.Prime 212292779 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (947,1), (112087,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_947
  · exact prime_112087

theorem prime_3291141193 : Nat.Prime 3291141193 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (137130883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_137130883

theorem prime_90679826441 : Nat.Prime 90679826441 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1), (37,1), (241,1), (36319,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_36319

theorem prime_10908238529 : Nat.Prime 10908238529 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (11,1), (379,1), (40883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_379
  · exact prime_40883

theorem prime_172541 : Nat.Prime 172541 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (5,1), (8627,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_8627

theorem prime_847697 : Nat.Prime 847697 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (52981,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_52981

theorem prime_6088464580318019 : Nat.Prime 6088464580318019 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (897601,1), (3391520609,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_897601
  · exact prime_3391520609

theorem prime_45145911384851 : Nat.Prime 45145911384851 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,2), (364759,1), (2475383,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_364759
  · exact prime_2475383

theorem prime_11897 : Nat.Prime 11897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1487

theorem prime_15155962512479 : Nat.Prime 15155962512479 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (29,1), (68521,1), (3813571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_68521
  · exact prime_3813571

theorem prime_13137947 : Nat.Prime 13137947 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (6568973,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_6568973

theorem prime_2312809 : Nat.Prime 2312809 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (29,1), (3323,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_3323

theorem prime_17241979782471361 : Nat.Prime 17241979782471361 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (3,1), (5,1), (7,1), (213043,1), (12043441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_213043
  · exact prime_12043441

end OMA.TenPrimes
