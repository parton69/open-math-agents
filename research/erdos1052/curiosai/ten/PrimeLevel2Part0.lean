import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3
import PrimeLevel0Part4
import PrimeLevel1Part0
import PrimeLevel1Part1
import PrimeLevel1Part2

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_4209809 : Nat.Prime 4209809 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (107,1), (2459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_107
  · exact prime_2459

theorem prime_6700417 : Nat.Prime 6700417 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,1), (17449,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_17449

theorem prime_13454377 : Nat.Prime 13454377 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,3), (3,1), (13,1), (29,1), (1487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_1487

theorem prime_13664473 : Nat.Prime 13664473 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (79,1), (7207,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_7207

theorem prime_17414009 : Nat.Prime 17414009 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (397,1), (5483,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_397
  · exact prime_5483

theorem prime_31675363 : Nat.Prime 31675363 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (181,1), (29167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_29167

theorem prime_38226289 : Nat.Prime 38226289 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (137,1), (5813,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_5813

theorem prime_56409643 : Nat.Prime 56409643 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (71,1), (14713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_14713

theorem prime_75005713 : Nat.Prime 75005713 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (167,1), (3119,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_3119

theorem prime_175949 : Nat.Prime 175949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (43987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_43987

theorem prime_110459 : Nat.Prime 110459 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (55229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_55229

theorem prime_258803 : Nat.Prime 258803 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (129401,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_129401

theorem prime_596834617 : Nat.Prime 596834617 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (7,1), (29,1), (122503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_122503

theorem prime_823679683 : Nat.Prime 823679683 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (7,1), (17,1), (1153613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_1153613

theorem prime_152203 : Nat.Prime 152203 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (25367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_25367

theorem prime_1824726041 : Nat.Prime 1824726041 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (37,1), (59,1), (20897,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_20897

theorem prime_1871670769 : Nat.Prime 1871670769 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,4), (3,1), (11,1), (193,1), (18367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_193
  · exact prime_18367

theorem prime_2486265371 : Nat.Prime 2486265371 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (283,1), (878539,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_283
  · exact prime_878539

theorem prime_2796392419 : Nat.Prime 2796392419 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (191,1), (577,1), (4229,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_191
  · exact OMA.CunninghamPrimes.prime_577
  · exact prime_4229

theorem prime_2903110321 : Nat.Prime 2903110321 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,1), (5,1), (11,1), (19,1), (31,1), (1867,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_1867

theorem prime_3173389601 : Nat.Prime 3173389601 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,5), (5,2), (571,1), (6947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_571
  · exact prime_6947

theorem prime_4925419 : Nat.Prime 4925419 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (29,1), (28307,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_28307

theorem prime_6190092443 : Nat.Prime 6190092443 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (23,2), (97,1), (60317,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_60317

theorem prime_6927735019 : Nat.Prime 6927735019 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (109,1), (10592867,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_10592867

theorem prime_8831418697 : Nat.Prime 8831418697 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,2), (41,1), (2991673,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_2991673

theorem prime_10425285443 : Nat.Prime 10425285443 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (13,1), (36452047,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_36452047

theorem prime_1441883 : Nat.Prime 1441883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (55457,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_55457

theorem prime_1247063 : Nat.Prime 1247063 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (623531,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_623531

theorem prime_14254355329 : Nat.Prime 14254355329 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,7), (3,1), (71,1), (522827,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_522827

theorem prime_15736774913 : Nat.Prime 15736774913 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (139,1), (442243,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_442243

theorem prime_18885983617 : Nat.Prime 18885983617 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,7), (3,2), (401,1), (40883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_401
  · exact prime_40883

theorem prime_25829691707 : Nat.Prime 25829691707 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (13,1), (2909,1), (48787,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_2909
  · exact prime_48787

theorem prime_1084219 : Nat.Prime 1084219 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (137,1), (1319,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_1319

theorem prime_35374479827 : Nat.Prime 35374479827 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,1), (23,1), (173,1), (635021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_173
  · exact prime_635021

theorem prime_35534561977 : Nat.Prime 35534561977 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,4), (19,1), (313,1), (9221,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_313
  · exact prime_9221

theorem prime_72068132891 : Nat.Prime 72068132891 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (13,1), (859,1), (645367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_859
  · exact prime_645367

theorem prime_77158673929 : Nat.Prime 77158673929 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,3), (7,1), (73,1), (699053,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_699053

theorem prime_104399276341 : Nat.Prime 104399276341 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (59,1), (29491321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_29491321

theorem prime_15285323 : Nat.Prime 15285323 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (13,1), (587897,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_587897

theorem prime_197002597249 : Nat.Prime 197002597249 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,7), (3,2), (59,1), (197,1), (14713,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_14713

theorem prime_219256122131 : Nat.Prime 219256122131 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (223,1), (293,1), (335567,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_223
  · exact OMA.CunninghamPrimes.prime_293
  · exact prime_335567

theorem prime_328006342451 : Nat.Prime 328006342451 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,2), (47,1), (139577167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_139577167

theorem prime_415141630193 : Nat.Prime 415141630193 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (103,1), (251906329,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_251906329

theorem prime_415878438361 : Nat.Prime 415878438361 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (5,1), (7,1), (11,1), (45008489,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_45008489

theorem prime_443069456129 : Nat.Prime 443069456129 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,8), (13,1), (17,1), (7831403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_7831403

theorem prime_528209783809 : Nat.Prime 528209783809 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,10), (3,1), (7,1), (53,1), (463459,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_463459

theorem prime_773339215189 : Nat.Prime 773339215189 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (443,1), (9283,1), (15671,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_443
  · exact prime_9283
  · exact prime_15671

theorem prime_775168188161 : Nat.Prime 775168188161 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,8), (5,1), (151,1), (4010597,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_151
  · exact prime_4010597

theorem prime_7727 : Nat.Prime 7727 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3863

theorem prime_1074456464321 : Nat.Prime 1074456464321 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,6), (5,1), (179,1), (389,1), (48221,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_179
  · exact OMA.CunninghamPrimes.prime_389
  · exact prime_48221

theorem prime_58421933 : Nat.Prime 58421933 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (23,1), (635021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_635021

theorem prime_1807447391779 : Nat.Prime 1807447391779 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,1), (3,1), (7,1), (71,1), (313,1), (431,1), (4493,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_313
  · exact OMA.CunninghamPrimes.prime_431
  · exact prime_4493

theorem prime_336247 : Nat.Prime 336247 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (56041,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_56041

theorem prime_27211 : Nat.Prime 27211 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (5,1), (907,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_907

theorem prime_3630105520141 : Nat.Prime 3630105520141 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (11,1), (269,1), (397,1), (51503,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_269
  · exact OMA.CunninghamPrimes.prime_397
  · exact prime_51503

theorem prime_4061132942857 : Nat.Prime 4061132942857 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (11,1), (157,1), (673,1), (145589,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_157
  · exact OMA.CunninghamPrimes.prime_673
  · exact prime_145589

theorem prime_4315199443523 : Nat.Prime 4315199443523 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (307,1), (1597,1), (400069,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_307
  · exact prime_1597
  · exact prime_400069

theorem prime_4776428166707 : Nat.Prime 4776428166707 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (461,1), (740072539,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_461
  · exact prime_740072539

theorem prime_5415624023749 : Nat.Prime 5415624023749 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (17,1), (23,1), (89,1), (12968821,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_89
  · exact prime_12968821

theorem prime_6699561451777 : Nat.Prime 6699561451777 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,8), (3,2), (23,1), (739,1), (171077,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_739
  · exact prime_171077

theorem prime_2385608807 : Nat.Prime 2385608807 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,2), (23,1), (1058389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_1058389

theorem prime_7155452470451 : Nat.Prime 7155452470451 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,2), (17,1), (23,1), (853,1), (429083,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_853
  · exact prime_429083

theorem prime_9640632099001 : Nat.Prime 9640632099001 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (5,3), (7,1), (571,1), (803989,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_571
  · exact prime_803989

theorem prime_12239719573537 : Nat.Prime 12239719573537 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,6), (7,1), (13,1), (41,1), (140627,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_140627

theorem prime_13952598148481 : Nat.Prime 13952598148481 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (71,1), (307055417,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_307055417

theorem prime_155027 : Nat.Prime 155027 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (77513,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_77513

theorem prime_15012732261073 : Nat.Prime 15012732261073 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (7,1), (13,1), (379,1), (9068551,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_379
  · exact prime_9068551

theorem prime_479623979 : Nat.Prime 479623979 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (43,1), (5577023,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_5577023

theorem prime_173716541 : Nat.Prime 173716541 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (17,1), (510931,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_510931

theorem prime_1093308299 : Nat.Prime 1093308299 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (19,1), (73,2), (5399,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_5399

theorem prime_25792643401363 : Nat.Prime 25792643401363 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (67,1), (277,1), (4703,1), (16417,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_67
  · exact OMA.CunninghamPrimes.prime_277
  · exact prime_4703
  · exact prime_16417

theorem prime_28059810762433 : Nat.Prime 28059810762433 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (41,1), (53,1), (67254877,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_67254877

theorem prime_28739737348957 : Nat.Prime 28739737348957 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,3), (181,1), (1470213697,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_1470213697

theorem prime_71419 : Nat.Prime 71419 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (11903,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_11903

theorem prime_25469 : Nat.Prime 25469 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (6367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_6367

theorem prime_62438341552073 : Nat.Prime 62438341552073 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (23,1), (593,1), (572240831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_593
  · exact prime_572240831

theorem prime_19833973 : Nat.Prime 19833973 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (1652831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1652831

theorem prime_51897126773 : Nat.Prime 51897126773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1487,1), (8725139,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1487
  · exact prime_8725139

theorem prime_1068602021 : Nat.Prime 1068602021 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (53430101,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_53430101

theorem prime_81773 : Nat.Prime 81773 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (20443,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_20443

theorem prime_89618875387061 : Nat.Prime 89618875387061 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (5,1), (17,1), (73,1), (79,1), (191,1), (239297,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_79
  · exact OMA.CunninghamPrimes.prime_191
  · exact prime_239297

theorem prime_107775231312019 : Nat.Prime 107775231312019 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (37,1), (571,1), (850217189,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_571
  · exact prime_850217189

theorem prime_108902775905377 : Nat.Prime 108902775905377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,5), (3,1), (461,1), (2460746021,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_461
  · exact prime_2460746021

theorem prime_20960550629 : Nat.Prime 20960550629 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (599,1), (8748143,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_599
  · exact prime_8748143

theorem prime_135764017104229 : Nat.Prime 135764017104229 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (389,1), (49727,1), (584873,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_389
  · exact prime_49727
  · exact prime_584873

theorem prime_138991501037953 : Nat.Prime 138991501037953 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,3), (79,1), (509081623,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_509081623

theorem prime_146264881313513 : Nat.Prime 146264881313513 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,1), (73,1), (353,1), (367,1), (148711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_353
  · exact OMA.CunninghamPrimes.prime_367
  · exact prime_148711

theorem prime_1316621 : Nat.Prime 1316621 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (65831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_65831

theorem prime_71925114571 : Nat.Prime 71925114571 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (29527,1), (81197,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_29527
  · exact prime_81197

theorem prime_273417303839929 : Nat.Prime 273417303839929 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,1), (29,1), (379,1), (1019,1), (1017193,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_379
  · exact OMA.CunninghamPrimes.prime_1019
  · exact prime_1017193

theorem prime_345767385170491 : Nat.Prime 345767385170491 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (5,1), (23,1), (211,1), (3853,1), (616387,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_211
  · exact prime_3853
  · exact prime_616387

theorem prime_46679 : Nat.Prime 46679 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (23339,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_23339

theorem prime_104599987 : Nat.Prime 104599987 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (1049,1), (16619,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_1049
  · exact prime_16619

theorem prime_1023398150341859 : Nat.Prime 1023398150341859 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (163,1), (3139258129883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_163
  · exact prime_3139258129883

theorem prime_1081756861144651 : Nat.Prime 1081756861144651 := by
  apply OMA.Pratt.verify (g := 14) (fs := [(2,1), (3,2), (5,2), (53,1), (643,1), (5507,1), (12809,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_643
  · exact prime_5507
  · exact prime_12809

theorem prime_1110671633637523 : Nat.Prime 1110671633637523 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (11,1), (359,1), (15625216421,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_359
  · exact prime_15625216421

theorem prime_3094652269 : Nat.Prime 3094652269 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (85962563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_85962563

theorem prime_586709129399 : Nat.Prime 586709129399 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (7,2), (2767,1), (2163653,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_2767
  · exact prime_2163653

theorem prime_143391707 : Nat.Prime 143391707 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (3117211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_3117211

theorem prime_766301643409 : Nat.Prime 766301643409 := by
  apply OMA.Pratt.verify (g := 51) (fs := [(2,4), (3,1), (7,1), (2280659653,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_2280659653

theorem prime_1150063 : Nat.Prime 1150063 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (191677,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_191677

theorem prime_2356759188941953 : Nat.Prime 2356759188941953 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,1), (61,1), (463,1), (2939,1), (73939,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_463
  · exact prime_2939
  · exact prime_73939

theorem prime_2607411387302489 : Nat.Prime 2607411387302489 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (13,2), (887,1), (3299,1), (659063,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_887
  · exact prime_3299
  · exact prime_659063

theorem prime_317012317 : Nat.Prime 317012317 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (26417693,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_26417693

theorem prime_1264530511 : Nat.Prime 1264530511 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,1), (3,2), (5,1), (14050339,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_14050339

theorem prime_13360603 : Nat.Prime 13360603 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (2226767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_2226767

theorem prime_5941035366826969 : Nat.Prime 5941035366826969 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,2), (23,1), (157,1), (22850839129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_157
  · exact prime_22850839129

theorem prime_6996402304983061 : Nat.Prime 6996402304983061 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (137,1), (373,1), (653,1), (3494467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_137
  · exact OMA.CunninghamPrimes.prime_373
  · exact prime_653
  · exact prime_3494467

theorem prime_7455099975844049 : Nat.Prime 7455099975844049 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (11,1), (193,1), (219474210311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_193
  · exact prime_219474210311

theorem prime_8892992859964273 : Nat.Prime 8892992859964273 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (101,1), (311,1), (1966091333,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_311
  · exact prime_1966091333

theorem prime_9070197542196643 : Nat.Prime 9070197542196643 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (73,1), (4799,1), (1438370047,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_4799
  · exact prime_1438370047

theorem prime_252997352221 : Nat.Prime 252997352221 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (349,1), (727,1), (16619,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_349
  · exact prime_727
  · exact prime_16619

theorem prime_1132045531 : Nat.Prime 1132045531 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (7,2), (11,1), (70009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_70009

theorem prime_17751783757817897 : Nat.Prime 17751783757817897 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (17,1), (89,1), (157,1), (211,1), (44272187,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_157
  · exact OMA.CunninghamPrimes.prime_211
  · exact prime_44272187

theorem prime_18584774046020617 : Nat.Prime 18584774046020617 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (7,1), (89,1), (197,1), (2663,1), (2369303,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_2663
  · exact prime_2369303

theorem prime_22170214192500421 : Nat.Prime 22170214192500421 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,1), (29,1), (113,1), (112756658491,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_112756658491

theorem prime_1628638733 : Nat.Prime 1628638733 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (7,1), (19,1), (239,1), (12809,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_239
  · exact prime_12809

theorem prime_2821726031 : Nat.Prime 2821726031 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (307,1), (919129,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_307
  · exact prime_919129

theorem prime_29126056043168521 : Nat.Prime 29126056043168521 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (31,1), (108893,1), (71901637,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_108893
  · exact prime_71901637

theorem prime_29261114397558193 : Nat.Prime 29261114397558193 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (17,1), (79,1), (251,1), (263,1), (6876131,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_79
  · exact OMA.CunninghamPrimes.prime_251
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_6876131

end OMA.TenPrimes
