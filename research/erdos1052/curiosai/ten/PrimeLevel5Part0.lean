import CunninghamPrimes
import PrimeLevel0Part0
import PrimeLevel0Part1
import PrimeLevel0Part2
import PrimeLevel0Part4
import PrimeLevel0Part5
import PrimeLevel1Part1
import PrimeLevel1Part3
import PrimeLevel4Part0

/-! A dependency layer of verified prime seeds. -/
namespace OMA.TenPrimes

theorem prime_178925762979037 : Nat.Prime 178925762979037 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,2), (79,1), (181,1), (347587949,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_79
  · exact OMA.CunninghamPrimes.prime_181
  · exact prime_347587949

theorem prime_2058017388830521 : Nat.Prime 2058017388830521 := by
  apply OMA.Pratt.verify (g := 7) (fs := [(2,3), (3,1), (5,1), (13,1), (569,1), (2318527093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_569
  · exact prime_2318527093

theorem prime_92525303484856757 : Nat.Prime 92525303484856757 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,2), (211,1), (367,1), (2287,1), (130612831,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_211
  · exact OMA.CunninghamPrimes.prime_367
  · exact prime_2287
  · exact prime_130612831

theorem prime_491003369344660409 : Nat.Prime 491003369344660409 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (113,1), (5861,1), (92671100507,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_113
  · exact OMA.CunninghamPrimes.prime_5861
  · exact prime_92671100507

theorem prime_491981122308467411 : Nat.Prime 491981122308467411 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (5,1), (31,1), (61,1), (317,1), (82072497203,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_31
  · exact OMA.CunninghamPrimes.prime_61
  · exact prime_317
  · exact prime_82072497203

theorem prime_15316934231051174801 : Nat.Prime 15316934231051174801 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,4), (5,2), (13,1), (17,1), (43,1), (1753,1), (2298630743,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_43
  · exact prime_1753
  · exact prime_2298630743

theorem prime_20837062885084633147 : Nat.Prime 20837062885084633147 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (367,1), (4261,1), (2220790820093,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_367
  · exact prime_4261
  · exact prime_2220790820093

theorem prime_20468009784290989308737 : Nat.Prime 20468009784290989308737 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,6), (41,1), (97,1), (80415552647610437,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_41
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_80415552647610437

theorem prime_1351710731785981752792617 : Nat.Prime 1351710731785981752792617 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (19,1), (97,1), (383,1), (239369970169036633,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_97
  · exact prime_383
  · exact prime_239369970169036633

theorem prime_89531744974547220949 : Nat.Prime 89531744974547220949 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (3,1), (3014941,1), (2474668243219,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact prime_3014941
  · exact prime_2474668243219

theorem prime_81514868646704507393379787 : Nat.Prime 81514868646704507393379787 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,2), (173,1), (229,1), (114309609857026174781,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_173
  · exact OMA.CunninghamPrimes.prime_229
  · exact prime_114309609857026174781

theorem prime_185245489299285834957735107 : Nat.Prime 185245489299285834957735107 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (13,2), (29,1), (919,1), (2937780827353237741,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_29
  · exact prime_919
  · exact prime_2937780827353237741

theorem prime_1377062372371126895706481139 : Nat.Prime 1377062372371126895706481139 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (7,1), (13,1), (31,1), (839,1), (290909945452340651251,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_13
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_839
  · exact prime_290909945452340651251

theorem prime_11054184582797800455736061107 : Nat.Prime 11054184582797800455736061107 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (11,2), (2175164223297481396248733,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact prime_2175164223297481396248733

theorem prime_105670649433473243107529297593 : Nat.Prime 105670649433473243107529297593 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (11,1), (797,1), (502217831230149248638499,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_797
  · exact prime_502217831230149248638499

theorem prime_208665022472591302634938023901 : Nat.Prime 208665022472591302634938023901 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,2), (3,1), (5,2), (7,2), (443,1), (32042662500973772306159,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_443
  · exact prime_32042662500973772306159

theorem prime_251951573867253012259144010843 : Nat.Prime 251951573867253012259144010843 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,1), (7,1), (17,1), (167,1), (197,1), (50333,1), (155291,1), (4116786248647,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_17
  · exact OMA.CunninghamPrimes.prime_167
  · exact OMA.CunninghamPrimes.prime_197
  · exact prime_50333
  · exact prime_155291
  · exact prime_4116786248647

theorem prime_349621839326921795694385454593 : Nat.Prime 349621839326921795694385454593 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,9), (3,2), (47,1), (1614314787081310005237817,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_47
  · exact prime_1614314787081310005237817

theorem prime_585247035817421503153 : Nat.Prime 585247035817421503153 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,4), (3,1), (11,1), (31,1), (35755561816802389,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_31
  · exact prime_35755561816802389

theorem prime_2492985246309625270804406373331 : Nat.Prime 2492985246309625270804406373331 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,1), (3,2), (5,1), (7,1), (313,1), (733,1), (17247686380478085939679,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_313
  · exact OMA.CunninghamPrimes.prime_733
  · exact prime_17247686380478085939679

theorem prime_256315378483819457414377 : Nat.Prime 256315378483819457414377 := by
  apply OMA.Pratt.verify (g := 5) (fs := [(2,3), (3,1), (241,1), (44314553679775148239,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_241
  · exact prime_44314553679775148239

theorem prime_114918445854535801087 : Nat.Prime 114918445854535801087 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,3), (7,1), (304017052525226987,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_304017052525226987

theorem prime_167684356644379501823569 : Nat.Prime 167684356644379501823569 := by
  apply OMA.Pratt.verify (g := 11) (fs := [(2,4), (3,2), (7,1), (5347,1), (31111563197501993,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact prime_5347
  · exact prime_31111563197501993

theorem prime_691386766283778368358422249 : Nat.Prime 691386766283778368358422249 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,3), (1471,1), (58751424735195306624611,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact prime_1471
  · exact prime_58751424735195306624611

theorem prime_11011808951971745915313242336927641 : Nat.Prime 11011808951971745915313242336927641 := by
  apply OMA.Pratt.verify (g := 13) (fs := [(2,3), (3,1), (5,1), (149,1), (233,1), (51473,1), (51351809502447363636017,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_149
  · exact OMA.CunninghamPrimes.prime_233
  · exact prime_51473
  · exact prime_51351809502447363636017

theorem prime_51542639524661795300074174250365699 : Nat.Prime 51542639524661795300074174250365699 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,1), (3,1), (7,1), (11,1), (139,1), (2063,1), (389054686774116311763206347,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_7
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_139
  · exact prime_2063
  · exact prime_389054686774116311763206347

theorem prime_576694829762330794568961139476826913 : Nat.Prime 576694829762330794568961139476826913 := by
  apply OMA.Pratt.verify (g := 3) (fs := [(2,5), (11,1), (109,1), (313,1), (945389,1), (50795122741188928805387,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_11
  · exact OMA.CunninghamPrimes.prime_109
  · exact OMA.CunninghamPrimes.prime_313
  · exact prime_945389
  · exact prime_50795122741188928805387

theorem prime_6571488660028563369332066154149 : Nat.Prime 6571488660028563369332066154149 := by
  apply OMA.Pratt.verify (g := 2) (fs := [(2,2), (79,1), (20795850189963808130797677703,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_79
  · exact prime_20795850189963808130797677703

theorem prime_1303614986151827435932039 : Nat.Prime 1303614986151827435932039 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,1), (3,1), (19,2), (167,1), (3603914017261398079,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_3
  · exact OMA.CunninghamPrimes.prime_19
  · exact OMA.CunninghamPrimes.prime_167
  · exact prime_3603914017261398079

theorem prime_57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  apply OMA.Pratt.verify (g := 6) (fs := [(2,3), (5,1), (83,1), (383,1), (4049,1), (11248342573613,1)]) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.CunninghamPrimes.prime_2
  · exact OMA.CunninghamPrimes.prime_5
  · exact OMA.CunninghamPrimes.prime_83
  · exact prime_383
  · exact prime_4049
  · exact prime_11248342573613

end OMA.TenPrimes
