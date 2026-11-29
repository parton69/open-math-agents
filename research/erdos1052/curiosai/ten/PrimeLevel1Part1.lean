import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3
import PrimeLevel0Part4

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_5203536083 : Nat.Prime 5203536083 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (281,1), (9258961,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_281
  · exact prime_9258961

theorem prime_5333388961 : Nat.Prime 5333388961 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (5,1), (337,1), (32971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_337
  · exact prime_32971

theorem prime_5344743097 : Nat.Prime 5344743097 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,3), (3,3), (7,1), (11,1), (211,1), (1523,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_211
  · exact prime_1523

theorem prime_5612260289 : Nat.Prime 5612260289 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (439,1), (199753,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_439
  · exact prime_199753

theorem prime_5661492593 : Nat.Prime 5661492593 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,1), (17,1), (227,1), (13099,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_227
  · exact prime_13099

theorem prime_5972216269 : Nat.Prime 5972216269 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (19,1), (29,1), (191,1), (4729,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_191
  · exact prime_4729

theorem prime_6156182033 : Nat.Prime 6156182033 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,2), (11,1), (13,1), (43,1), (1277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_1277

theorem prime_60317 : Nat.Prime 60317 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (887,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_887

theorem prime_6562222067 : Nat.Prime 6562222067 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (257,1), (743,1), (17183,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_257
  · exact prime_743
  · exact prime_17183

theorem prime_10592867 : Nat.Prime 10592867 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (1171,1), (4523,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1171
  · exact prime_4523

theorem prime_7520796641 : Nat.Prime 7520796641 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (7,1), (331,1), (20287,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_331
  · exact prime_20287

theorem prime_2991673 : Nat.Prime 2991673 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,2), (37,1), (1123,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_1123

theorem prime_10212446539 : Nat.Prime 10212446539 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (7,1), (97,1), (251,1), (3329,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_97
  · exact OMA.CunninghamPrimes.prime_251
  · exact prime_3329

theorem prime_10411181203 : Nat.Prime 10411181203 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (101,1), (241,1), (71287,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_71287

theorem prime_36452047 : Nat.Prime 36452047 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (17,1), (43,1), (8311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_8311

theorem prime_10856405213 : Nat.Prime 10856405213 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (19,1), (59,1), (373,1), (6491,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_373
  · exact prime_6491

theorem prime_55457 : Nat.Prime 55457 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (1733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1733

theorem prime_11342687617 : Nat.Prime 11342687617 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,7), (3,2), (13,1), (239,1), (3169,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_239
  · exact prime_3169

theorem prime_12550478467 : Nat.Prime 12550478467 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (59,1), (653,1), (54293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_653
  · exact prime_54293

theorem prime_12961064789 : Nat.Prime 12961064789 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (7,1), (23,1), (149,1), (293,1), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_149
  · exact OMA.CunninghamPrimes.prime_293
  · exact prime_461

theorem prime_623531 : Nat.Prime 623531 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (23,1), (2711,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_2711

theorem prime_522827 : Nat.Prime 522827 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (73,1), (3581,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_3581

theorem prime_442243 : Nat.Prime 442243 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,2), (79,1), (311,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_311

theorem prime_15840460057 : Nat.Prime 15840460057 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (17,1), (19,1), (43,1), (47521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_47521

theorem prime_16729032587 : Nat.Prime 16729032587 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (7,1), (101,1), (3389,1), (3491,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_3389
  · exact prime_3491

theorem prime_18558466369 : Nat.Prime 18558466369 := by
  apply OMA.Pratt.verify (g := 37) (fs := [(2,6), (3,1), (13,1), (709,1), (10487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact prime_709
  · exact prime_10487

theorem prime_40883 : Nat.Prime 40883 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (20441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_20441

theorem prime_23877647873 : Nat.Prime 23877647873 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (13,1), (29,1), (103,1), (1201,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_1201

theorem prime_2909 : Nat.Prime 2909 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (727,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_727

theorem prime_26955961001 : Nat.Prime 26955961001 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,3), (61,1), (647,1), (683,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_61
  · exact prime_647
  · exact OMA.CunninghamPrimes.prime_683

theorem prime_1319 : Nat.Prime 1319 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_659

theorem prime_635021 : Nat.Prime 635021 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (31751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_31751

theorem prime_35532364099 : Nat.Prime 35532364099 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (7,1), (11,1), (229,1), (263,1), (1277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_229
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_1277

theorem prime_9221 : Nat.Prime 9221 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_461

theorem prime_46908728641 : Nat.Prime 46908728641 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (3,3), (5,1), (5429251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_5429251

theorem prime_47635010587 : Nat.Prime 47635010587 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (173,1), (2437,1), (6277,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_173
  · exact OMA.CunninghamPrimes.prime_2437
  · exact prime_6277

theorem prime_51861618869 : Nat.Prime 51861618869 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (331,1), (599,1), (65393,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_331
  · exact OMA.CunninghamPrimes.prime_599
  · exact prime_65393

theorem prime_57461778571 : Nat.Prime 57461778571 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (7,1), (61,1), (349,1), (12853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_349
  · exact prime_12853

theorem prime_645367 : Nat.Prime 645367 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (3,1), (29,1), (3709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_3709

theorem prime_73205584889 : Nat.Prime 73205584889 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (571,1), (16025741,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_571
  · exact prime_16025741

theorem prime_2063 : Nat.Prime 2063 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (1031,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1031

theorem prime_699053 : Nat.Prime 699053 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (174763,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_174763

theorem prime_77852679293 : Nat.Prime 77852679293 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (29,1), (239,1), (839,1), (3347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_239
  · exact prime_839
  · exact prime_3347

theorem prime_78527789689 : Nat.Prime 78527789689 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (431,1), (439,1), (17293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_431
  · exact prime_439
  · exact prime_17293

theorem prime_4703 : Nat.Prime 4703 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (2351,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2351

theorem prime_95741909371 : Nat.Prime 95741909371 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,2), (5,1), (131,1), (251,1), (32353,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_131
  · exact OMA.CunninghamPrimes.prime_251
  · exact prime_32353

theorem prime_99972364781 : Nat.Prime 99972364781 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (17,1), (263,1), (1118009,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_263
  · exact prime_1118009

theorem prime_29491321 : Nat.Prime 29491321 := by
  apply OMA.Pratt.verify (g := 17) (fs := [(2,3), (3,1), (5,1), (53,1), (4637,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_53
  · exact prime_4637

theorem prime_111349165273 : Nat.Prime 111349165273 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (47,1), (61,1), (331,1), (4889,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_331
  · exact prime_4889

theorem prime_5387 : Nat.Prime 5387 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (2693,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2693

theorem prime_152874915601 : Nat.Prime 152874915601 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,4), (3,1), (5,2), (11,1), (197,1), (58789,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_58789

theorem prime_165768537521 : Nat.Prime 165768537521 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (47,1), (2887,1), (15271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_2887
  · exact prime_15271

theorem prime_587897 : Nat.Prime 587897 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (43,1), (1709,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_1709

theorem prime_335567 : Nat.Prime 335567 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (11,1), (2179,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_2179

theorem prime_275415303169 : Nat.Prime 275415303169 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,10), (3,4), (19,1), (174763,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_174763

theorem prime_286297736737 : Nat.Prime 286297736737 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,5), (3,1), (11,1), (79,2), (43441,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_43441

theorem prime_139577167 : Nat.Prime 139577167 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (1151,1), (6737,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1151
  · exact prime_6737

theorem prime_372454540993 : Nat.Prime 372454540993 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,2), (97,1), (163,1), (40897,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_97
  · exact OMA.CunninghamPrimes.prime_163
  · exact prime_40897

theorem prime_251906329 : Nat.Prime 251906329 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,3), (83,1), (14051,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_14051

theorem prime_45008489 : Nat.Prime 45008489 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (7,1), (41,1), (19603,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_19603

theorem prime_7831403 : Nat.Prime 7831403 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (523,1), (7487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_523
  · exact prime_7487

theorem prime_492717674609 : Nat.Prime 492717674609 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (17,1), (61,1), (139,1), (213641,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_61
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_213641

theorem prime_463459 : Nat.Prime 463459 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (77243,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_77243

theorem prime_535070645969 : Nat.Prime 535070645969 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (101,1), (593,1), (647,1), (863,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_593
  · exact prime_647
  · exact prime_863

theorem prime_15671 : Nat.Prime 15671 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,1), (1567,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_1567

theorem prime_4010597 : Nat.Prime 4010597 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (113,1), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_467

theorem prime_3863 : Nat.Prime 3863 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (1931,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1931

theorem prime_810791440841 : Nat.Prime 810791440841 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (5,1), (47,1), (131,1), (337,1), (9769,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_131
  · exact OMA.CunninghamPrimes.prime_337
  · exact prime_9769

theorem prime_932184694939 : Nat.Prime 932184694939 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (3,1), (7,1), (647,1), (1097,1), (31271,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_647
  · exact prime_1097
  · exact prime_31271

theorem prime_48221 : Nat.Prime 48221 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (2411,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_2411

theorem prime_1133836730401 : Nat.Prime 1133836730401 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,5), (3,1), (5,2), (11,1), (31,1), (41,1), (33791,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_41
  · exact prime_33791

theorem prime_1134974373913 : Nat.Prime 1134974373913 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (167,1), (2749,1), (34337,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_2749
  · exact prime_34337

theorem prime_14011 : Nat.Prime 14011 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (5,1), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_467

theorem prime_4493 : Nat.Prime 4493 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (1123,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1123

theorem prime_2125457487809 : Nat.Prime 2125457487809 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (31,1), (97,1), (11044321,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_11044321

theorem prime_56041 : Nat.Prime 56041 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_467

theorem prime_3050841968833 : Nat.Prime 3050841968833 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,6), (3,1), (7,1), (197,1), (367,1), (31397,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_197
  · exact OMA.CunninghamPrimes.prime_367
  · exact prime_31397

theorem prime_51503 : Nat.Prime 51503 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (2341,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_2341

theorem prime_145589 : Nat.Prime 145589 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (17,1), (2141,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_2141

theorem prime_400069 : Nat.Prime 400069 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,2), (11113,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_11113

theorem prime_4714692062809 : Nat.Prime 4714692062809 := by
  apply OMA.Pratt.verify (g := 23) (fs := [(2,3), (3,1), (7,1), (13,1), (17,1), (317,1), (509,1), (787,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_317
  · exact OMA.CunninghamPrimes.prime_509
  · exact prime_787

theorem prime_740072539 : Nat.Prime 740072539 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,5), (919,1), (1657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_919
  · exact prime_1657

theorem prime_12968821 : Nat.Prime 12968821 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (5,1), (109,1), (661,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_661

theorem prime_2767 : Nat.Prime 2767 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_461

theorem prime_171077 : Nat.Prime 171077 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (19,1), (2251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_2251

theorem prime_1058389 : Nat.Prime 1058389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (89,1), (991,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_89
  · exact prime_991

theorem prime_429083 : Nat.Prime 429083 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (214541,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_214541

theorem prime_8633301049969 : Nat.Prime 8633301049969 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (7,1), (23,2), (569,1), (85363,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_569
  · exact prime_85363

theorem prime_803989 : Nat.Prime 803989 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,2), (3,2), (23,1), (971,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_971

theorem prime_140627 : Nat.Prime 140627 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (70313,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_70313

theorem prime_12763660054721 : Nat.Prime 12763660054721 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (5,1), (139,1), (439,1), (653651,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_439
  · exact prime_653651

theorem prime_13615553872073 : Nat.Prime 13615553872073 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (47,1), (823,1), (3719,1), (11831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_823
  · exact prime_3719
  · exact prime_11831

theorem prime_307055417 : Nat.Prime 307055417 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (38381927,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_38381927

theorem prime_77513 : Nat.Prime 77513 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (9689,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_9689

theorem prime_9068551 : Nat.Prime 9068551 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (5,2), (60457,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_60457

theorem prime_5577023 : Nat.Prime 5577023 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (253501,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_253501

theorem prime_510931 : Nat.Prime 510931 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,2), (5,1), (7,1), (811,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_811

theorem prime_5399 : Nat.Prime 5399 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (2699,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2699

theorem prime_18717738334417 : Nat.Prime 18717738334417 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,2), (11,1), (19,1), (23,1), (131,1), (151,1), (1367,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_151
  · exact OMA.CunninghamPrimes.prime_1367

theorem prime_21316654212673 : Nat.Prime 21316654212673 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,6), (3,1), (7,1), (13,1), (19,1), (1117,1), (57487,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_1117
  · exact prime_57487

theorem prime_67254877 : Nat.Prime 67254877 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (13,1), (131,1), (1097,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_1097

theorem prime_1470213697 : Nat.Prime 1470213697 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,6), (3,1), (7,1), (29,1), (67,1), (563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_67
  · exact prime_563

theorem prime_30500013280577 : Nat.Prime 30500013280577 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (7,2), (43,1), (103,1), (113,1), (19433,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_103
  · exact OMA.CunninghamPrimes.prime_113
  · exact prime_19433

theorem prime_11903 : Nat.Prime 11903 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (11,1), (541,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_541

theorem prime_37368615235403 : Nat.Prime 37368615235403 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (11,1), (31,1), (43,2), (173,1), (171293,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_173
  · exact prime_171293

theorem prime_6367 : Nat.Prime 6367 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (1061,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1061

theorem prime_6899 : Nat.Prime 6899 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3449,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3449

theorem prime_572240831 : Nat.Prime 572240831 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,1), (5,1), (7,1), (71,1), (97,1), (1187,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_71
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_1187

theorem prime_1652831 : Nat.Prime 1652831 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (5,1), (197,1), (839,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_839

theorem prime_70334392823809 : Nat.Prime 70334392823809 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,12), (3,1), (23,1), (89,1), (2796203,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_89
  · exact prime_2796203

theorem prime_76119208744309 : Nat.Prime 76119208744309 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (59,1), (241,1), (4591,1), (97171,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_4591
  · exact prime_97171

theorem prime_8725139 : Nat.Prime 8725139 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (4362569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_4362569

theorem prime_53430101 : Nat.Prime 53430101 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,2), (534301,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_534301

theorem prime_20443 : Nat.Prime 20443 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (3407,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_3407

theorem prime_239297 : Nat.Prime 239297 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (3739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3739

theorem prime_850217189 : Nat.Prime 850217189 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (4733,1), (44909,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_4733
  · exact prime_44909

theorem prime_2460746021 : Nat.Prime 2460746021 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (4951,1), (24851,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_4951
  · exact prime_24851

theorem prime_8748143 : Nat.Prime 8748143 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (13,1), (23,1), (14629,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_14629

theorem prime_584873 : Nat.Prime 584873 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (29,1), (2521,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_2521

theorem prime_509081623 : Nat.Prime 509081623 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (7,1), (701,1), (17291,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_701
  · exact prime_17291

end OMA.TenPrimes
