import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part3
import PrimeLevel0Part5
import PrimeLevel1Part0
import PrimeLevel1Part2
import PrimeLevel1Part3
import PrimeLevel2Part1
import PrimeLevel2Part2
import PrimeLevel3Part0
import PrimeLevel3Part1

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_779704994617 : Nat.Prime 779704994617 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (229,1), (141867721,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_141867721

theorem prime_2549322536147 : Nat.Prime 2549322536147 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (617,1), (2065901569,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_617
  · exact prime_2065901569

theorem prime_15686603697451 : Nat.Prime 15686603697451 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,2), (7,1), (43,1), (347433083,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_347433083

theorem prime_37239639534523 : Nat.Prime 37239639534523 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (31,1), (101,1), (257,1), (857029,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_101
  · exact OMA.CunninghamPrimes.prime_257
  · exact prime_857029

theorem prime_67535788803713 : Nat.Prime 67535788803713 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (283,1), (1864393463,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_283
  · exact prime_1864393463

theorem prime_80377573236449 : Nat.Prime 80377573236449 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (19,1), (71,1), (1861971211,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_71
  · exact prime_1861971211

theorem prime_347587949 : Nat.Prime 347587949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (86896987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_86896987

theorem prime_1271332666556177 : Nat.Prime 1271332666556177 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (7,1), (131,1), (86650263533,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_131
  · exact prime_86650263533

theorem prime_2318527093 : Nat.Prime 2318527093 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (7,1), (27601513,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_27601513

theorem prime_2742094407638203 : Nat.Prime 2742094407638203 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (389,1), (1174847646803,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_389
  · exact prime_1174847646803

theorem prime_3830538323149121 : Nat.Prime 3830538323149121 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,6), (5,1), (11,1), (181,1), (6012271351,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_6012271351

theorem prime_15059828108442641 : Nat.Prime 15059828108442641 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,1), (23,1), (241,1), (33961365931,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_33961365931

theorem prime_24060283912401409 : Nat.Prime 24060283912401409 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,9), (3,2), (7,1), (229,1), (3257277467,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_3257277467

theorem prime_27395325377910797 : Nat.Prime 27395325377910797 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (43,1), (167,1), (953743398479,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_43
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_953743398479

theorem prime_32127963626435681 : Nat.Prime 32127963626435681 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (5,1), (137,1), (1465691771279,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_137
  · exact prime_1465691771279

theorem prime_130612831 : Nat.Prime 130612831 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (4353761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_4353761

theorem prime_92671100507 : Nat.Prime 92671100507 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (37,1), (1252312169,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_1252312169

theorem prime_82072497203 : Nat.Prime 82072497203 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (41036248601,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_41036248601

theorem prime_2883580030222424891 : Nat.Prime 2883580030222424891 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,3), (17,1), (49452581550719,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact prime_49452581550719

theorem prime_8142767081771726171 : Nat.Prime 8142767081771726171 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (13,1), (31,1), (103,1), (19616871237013,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_19616871237013

theorem prime_9293424294571360217 : Nat.Prime 9293424294571360217 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (7,1), (13,1), (601,1), (21240753265097,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_601
  · exact prime_21240753265097

theorem prime_2298630743 : Nat.Prime 2298630743 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (859,1), (1337969,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_859
  · exact prime_1337969

theorem prime_18890331057055511701 : Nat.Prime 18890331057055511701 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,2), (3,1), (5,2), (79,1), (797060382154241,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_797060382154241

theorem prime_2220790820093 : Nat.Prime 2220790820093 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (13,1), (37,1), (1154257183,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_1154257183

theorem prime_26831423036065352611 : Nat.Prime 26831423036065352611 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,1), (17,1), (257,1), (204710635813423,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_257
  · exact prime_204710635813423

theorem prime_95016376135553173181 : Nat.Prime 95016376135553173181 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (5,1), (11,1), (181,1), (2386147065182149,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_2386147065182149

theorem prime_441995541378330835457 : Nat.Prime 441995541378330835457 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,9), (11,1), (17,1), (19,2), (1801,1), (7100442359,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_1801
  · exact prime_7100442359

theorem prime_1280761337388845898643 : Nat.Prime 1280761337388845898643 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (23,1), (193,1), (6869636755322659,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_193
  · exact prime_6869636755322659

theorem prime_5519485418336288303251 : Nat.Prime 5519485418336288303251 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,3), (179,1), (41113485425223749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_41113485425223749

theorem prime_80415552647610437 : Nat.Prime 80415552647610437 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (83,1), (179,1), (14303,1), (94606679,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_83
  · exact OMA.CunninghamPrimes.prime_179
  · exact prime_14303
  · exact prime_94606679

theorem prime_74906924194076922022321 : Nat.Prime 74906924194076922022321 := by
  apply OMA.Pratt.verify (g := 19) (fs := [(2,4), (3,2), (5,1), (7,2), (109,1), (563,1), (34598597569057,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_109
  · exact prime_563
  · exact prime_34598597569057

theorem prime_79778881726281213651073 : Nat.Prime 79778881726281213651073 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,2), (73,1), (948664404089150657,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_73
  · exact prime_948664404089150657

theorem prime_130530323901899210670077 : Nat.Prime 130530323901899210670077 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (151,1), (12606615239,1), (17142571871,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_151
  · exact prime_12606615239
  · exact prime_17142571871

theorem prime_337570547050390415041769 : Nat.Prime 337570547050390415041769 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (163,1), (258873118903673631167,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_163
  · exact prime_258873118903673631167

theorem prime_768239607105037206095941 : Nat.Prime 768239607105037206095941 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,2), (3,3), (5,1), (37,1), (317,1), (479,1), (33413,1), (7578634517,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_37
  · exact prime_317
  · exact prime_479
  · exact prime_33413
  · exact prime_7578634517

theorem prime_239369970169036633 : Nat.Prime 239369970169036633 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (59,1), (169046589102427,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_169046589102427

theorem prime_2065255878519475622261353 : Nat.Prime 2065255878519475622261353 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,3), (3,3), (17,1), (19,1), (173,1), (119073079,1), (1437003767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_173
  · exact prime_119073079
  · exact prime_1437003767

theorem prime_5609122817914313723820539 : Nat.Prime 5609122817914313723820539 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (19,1), (383,1), (91870409,1), (4195047948233,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_383
  · exact prime_91870409
  · exact prime_4195047948233

theorem prime_9716134201585679932947173 : Nat.Prime 9716134201585679932947173 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (163,1), (223,1), (162751,1), (410598520605907,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_163
  · exact OMA.CunninghamPrimes.prime_223
  · exact prime_162751
  · exact prime_410598520605907

theorem prime_2474668243219 : Nat.Prime 2474668243219 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,1), (409,1), (1008422267,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_409
  · exact prime_1008422267

theorem prime_15395951896033322050978817 : Nat.Prime 15395951896033322050978817 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,10), (11,1), (389,1), (491,1), (175687,1), (40732698563,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_389
  · exact OMA.CunninghamPrimes.prime_491
  · exact prime_175687
  · exact prime_40732698563

theorem prime_114309609857026174781 : Nat.Prime 114309609857026174781 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (5,1), (7,2), (116642459037781811,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_116642459037781811

theorem prime_2937780827353237741 : Nat.Prime 2937780827353237741 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (5,1), (7,1), (6994716255602947,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_6994716255602947

theorem prime_206875670104957744917147613 : Nat.Prime 206875670104957744917147613 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,1), (17,1), (137,1), (523,1), (14153276605813264303,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_137
  · exact OMA.CunninghamPrimes.prime_523
  · exact prime_14153276605813264303

theorem prime_229634869879668984791701633 : Nat.Prime 229634869879668984791701633 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,7), (3,1), (107,1), (593,1), (7307,1), (1289819781460739,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_107
  · exact OMA.CunninghamPrimes.prime_593
  · exact prime_7307
  · exact prime_1289819781460739

theorem prime_548560489336890960473978059 : Nat.Prime 548560489336890960473978059 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,3), (211,1), (419,1), (29389,1), (3909754398506227,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_211
  · exact OMA.CunninghamPrimes.prime_419
  · exact prime_29389
  · exact prime_3909754398506227

theorem prime_999802854724715300883845411 : Nat.Prime 999802854724715300883845411 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (7,1), (29,1), (35521,1), (180689251,1), (76736296157,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_35521
  · exact prime_180689251
  · exact prime_76736296157

theorem prime_1192425792950157874662150001 : Nat.Prime 1192425792950157874662150001 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,4), (3,2), (5,5), (499,1), (726989,1), (7304499479957,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_499
  · exact prime_726989
  · exact prime_7304499479957

theorem prime_290909945452340651251 : Nat.Prime 290909945452340651251 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (5,4), (11,1), (2029,1), (3475782313453,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_2029
  · exact prime_3475782313453

theorem prime_3178641606717935496778334833 : Nat.Prime 3178641606717935496778334833 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,1), (31,1), (59,1), (401,1), (6451,1), (294479,1), (47529240749,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_59
  · exact prime_401
  · exact prime_6451
  · exact prime_294479
  · exact prime_47529240749

theorem prime_4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,7), (5,1), (101,1), (25301,1), (2523228945996153559,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_101
  · exact prime_25301
  · exact prime_2523228945996153559

theorem prime_4475130366518102084427698737 : Nat.Prime 4475130366518102084427698737 := by
  apply OMA.Pratt.verify (g := 22) (fs := [(2,4), (3,1), (7,1), (17,1), (53,1), (89,1), (251,1), (331,1), (4079,1), (490112970341,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_53
  · exact OMA.CunninghamPrimes.prime_89
  · exact OMA.CunninghamPrimes.prime_251
  · exact OMA.CunninghamPrimes.prime_331
  · exact OMA.CunninghamPrimes.prime_4079
  · exact prime_490112970341

theorem prime_5456646931831786367242204139 : Nat.Prime 5456646931831786367242204139 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (229,1), (691,1), (7793,1), (489329,1), (4521439223243,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_229
  · exact OMA.CunninghamPrimes.prime_691
  · exact prime_7793
  · exact prime_489329
  · exact prime_4521439223243

theorem prime_2175164223297481396248733 : Nat.Prime 2175164223297481396248733 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,2), (3,2), (367,1), (9277,1), (34061,1), (521024967913,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_367
  · exact prime_9277
  · exact OMA.CunninghamPrimes.prime_34061
  · exact prime_521024967913

theorem prime_77764617112817456421627629713 : Nat.Prime 77764617112817456421627629713 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (11,1), (139,1), (379133,1), (212292779,1), (13164564773,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_379133
  · exact prime_212292779
  · exact prime_13164564773

theorem prime_502217831230149248638499 : Nat.Prime 502217831230149248638499 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (19,1), (29,2), (47,1), (1843631,1), (181359652883,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_29
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_1843631
  · exact prime_181359652883

theorem prime_176177196937327118084628312251 : Nat.Prime 176177196937327118084628312251 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,3), (7,1), (23,1), (359,1), (863,1), (14127931055539928777,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_359
  · exact prime_863
  · exact prime_14127931055539928777

theorem prime_32042662500973772306159 : Nat.Prime 32042662500973772306159 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,1), (27947,1), (527179,1), (1087439997583,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_27947
  · exact prime_527179
  · exact prime_1087439997583

theorem prime_4116786248647 : Nat.Prime 4116786248647 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (1153,1), (198361099,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_1153
  · exact prime_198361099

theorem prime_1614314787081310005237817 : Nat.Prime 1614314787081310005237817 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (47,1), (83,1), (17242531691460629809,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_17242531691460629809

theorem prime_35755561816802389 : Nat.Prime 35755561816802389 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,2), (11,1), (90291822769703,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_90291822769703

theorem prime_762653049249738822648895115723 : Nat.Prime 762653049249738822648895115723 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (811,1), (1459,1), (2837,1), (16227943740986639671,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_811
  · exact OMA.CunninghamPrimes.prime_1459
  · exact prime_2837
  · exact prime_16227943740986639671

theorem prime_17247686380478085939679 : Nat.Prime 17247686380478085939679 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (29,1), (124783,1), (88264012432751,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_124783
  · exact prime_88264012432751

theorem prime_44314553679775148239 : Nat.Prime 44314553679775148239 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (1019,1), (1035435153039281,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_1019
  · exact prime_1035435153039281

theorem prime_292694927386576695497498001026561 : Nat.Prime 292694927386576695497498001026561 := by
  apply OMA.Pratt.verify (g := 15) (fs := [(2,9), (5,1), (907,1), (1259,1), (100124927214578975525027,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_907
  · exact OMA.CunninghamPrimes.prime_1259
  · exact prime_100124927214578975525027

theorem prime_304017052525226987 : Nat.Prime 304017052525226987 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (11,1), (3923,1), (3522548287781,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_3923
  · exact prime_3522548287781

theorem prime_31111563197501993 : Nat.Prime 31111563197501993 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (19,1), (21101,1), (9700077571,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact prime_21101
  · exact prime_9700077571

theorem prime_498386055746534779273231850742131 : Nat.Prime 498386055746534779273231850742131 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (73,1), (103,1), (1559,1), (4251671312269637715505853,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_73
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_1559
  · exact prime_4251671312269637715505853

theorem prime_58751424735195306624611 : Nat.Prime 58751424735195306624611 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (5,1), (5875142473519530662461,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact prime_5875142473519530662461

theorem prime_51351809502447363636017 : Nat.Prime 51351809502447363636017 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (3209488093902960227251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_3209488093902960227251

theorem prime_13453890779540632945331892129844577 : Nat.Prime 13453890779540632945331892129844577 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (17,1), (293,1), (26861,1), (106675511,1), (29457403856038493,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_293
  · exact prime_26861
  · exact prime_106675511
  · exact prime_29457403856038493

theorem prime_48111154791914771769582354405627641 : Nat.Prime 48111154791914771769582354405627641 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (5,1), (7,1), (103,1), (688333,1), (274928089,1), (8815213209994183,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_103
  · exact prime_688333
  · exact prime_274928089
  · exact prime_8815213209994183

theorem prime_389054686774116311763206347 : Nat.Prime 389054686774116311763206347 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (3,3), (139,1), (1523,1), (34033153146917030767,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_1523
  · exact prime_34033153146917030767

theorem prime_363408425861746508790313639089881017 : Nat.Prime 363408425861746508790313639089881017 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,2), (353,1), (11390341,1), (1255310220093339997182611,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_353
  · exact prime_11390341
  · exact prime_1255310220093339997182611

theorem prime_50795122741188928805387 : Nat.Prime 50795122741188928805387 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,1), (23,1), (1104241798721498452291,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_1104241798721498452291

theorem prime_1017228587161022218598932642491638987 : Nat.Prime 1017228587161022218598932642491638987 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (461,1), (6561857,1), (168136062961000623237172409,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_461
  · exact prime_6561857
  · exact prime_168136062961000623237172409

theorem prime_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 := by
  apply OMA.Pratt.verify (g := 10) (fs := [(2,1), (3,1), (5,1), (23,1), (31,2), (353,1), (797,1), (20390349929234344504446761,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_23
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_353
  · exact OMA.CunninghamPrimes.prime_797
  · exact prime_20390349929234344504446761

theorem prime_53568019129739502623243476233360296971 : Nat.Prime 53568019129739502623243476233360296971 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (5,1), (691,1), (11962997,1), (24000692995917783074068093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_691
  · exact prime_11962997
  · exact prime_24000692995917783074068093

theorem prime_20795850189963808130797677703 : Nat.Prime 20795850189963808130797677703 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,2), (7,1), (23,1), (361223,1), (440753,1), (1574029,1), (28634849,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_23
  · exact prime_361223
  · exact prime_440753
  · exact prime_1574029
  · exact prime_28634849

theorem prime_3603914017261398079 : Nat.Prime 3603914017261398079 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (31,1), (269327,1), (10277406707,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_269327
  · exact prime_10277406707

theorem prime_11248342573613 : Nat.Prime 11248342573613 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (2812085643403,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_2812085643403

end OMA.TenPrimes
