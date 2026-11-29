import Step

/-! Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.no7
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p != 2 && p != 257 && p != 7)
private theorem s0 : I [73, 61, 37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s1 : I [73, 61, 37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s0
private theorem s2 : I [61, 37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s3 : I [61, 37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s2
private theorem s4 : I [61, 37, 31, 19, 5, 3] 73 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [61, 37, 31, 19, 5, 3] 62 := Impossible.skip 73 (by decide +kernel) s4
private theorem s6 : I [73, 37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s7 : I [73, 37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s6
private theorem s8 : I [37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s9 : I [37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s8
private theorem s10 : I [37, 31, 19, 5, 3] 73 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [37, 31, 19, 5, 3] 62 := Impossible.skip 73 (by decide +kernel) s10
private theorem s12 : I [37, 31, 19, 5, 3] 61 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [37, 31, 19, 5, 3] 38 := Impossible.skip 61 (by decide +kernel) s12
private theorem s14 : I [61, 31, 19, 5, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s15 : I [61, 31, 19, 5, 3] 62 := Impossible.skip 123 (by decide +kernel) s14
private theorem s16 : I [31, 19, 5, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s17 : I [31, 19, 5, 3] 62 := Impossible.skip 123 (by decide +kernel) s16
private theorem s18 : I [31, 19, 5, 3] 61 := Impossible.cases (by decide +kernel) s15 s17
private theorem s19 : I [31, 19, 5, 3] 38 := Impossible.skip 61 (by decide +kernel) s18
private theorem s20 : I [31, 19, 5, 3] 37 := Impossible.cases (by decide +kernel) s13 s19
private theorem s21 : I [31, 19, 5, 3] 32 := Impossible.skip 37 (by decide +kernel) s20
private theorem s22 : I [37, 19, 5, 3] 73 := Impossible.stop 1 (by decide +kernel)
private theorem s23 : I [37, 19, 5, 3] 38 := Impossible.skip 73 (by decide +kernel) s22
private theorem s24 : I [19, 5, 3] 75 := Impossible.stop 1 (by decide +kernel)
private theorem s25 : I [19, 5, 3] 38 := Impossible.skip 75 (by decide +kernel) s24
private theorem s26 : I [19, 5, 3] 37 := Impossible.cases (by decide +kernel) s23 s25
private theorem s27 : I [19, 5, 3] 32 := Impossible.skip 37 (by decide +kernel) s26
private theorem s28 : I [19, 5, 3] 31 := Impossible.cases (by decide +kernel) s21 s27
private theorem s29 : I [19, 5, 3] 20 := Impossible.skip 31 (by decide +kernel) s28
private theorem s30 : I [5, 3] 31 := Impossible.stop 1 (by decide +kernel)
private theorem s31 : I [5, 3] 20 := Impossible.skip 31 (by decide +kernel) s30
private theorem s32 : I [5, 3] 19 := Impossible.cases (by decide +kernel) s29 s31
private theorem s33 : I [5, 3] 11 := Impossible.skip 19 (by decide +kernel) s32
private theorem s34 : I [5, 3] 6 := Impossible.skip 11 (by decide +kernel) s33
private theorem s35 : I [11, 3] 23 := Impossible.stop 1 (by decide +kernel)
private theorem s36 : I [11, 3] 12 := Impossible.skip 23 (by decide +kernel) s35
private theorem s37 : I [3] 23 := Impossible.stop 1 (by decide +kernel)
private theorem s38 : I [3] 12 := Impossible.skip 23 (by decide +kernel) s37
private theorem s39 : I [3] 11 := Impossible.cases (by decide +kernel) s36 s38
private theorem s40 : I [3] 6 := Impossible.skip 11 (by decide +kernel) s39
private theorem s41 : I [3] 5 := Impossible.cases (by decide +kernel) s34 s40
private theorem s42 : I [3] 4 := Impossible.skip 5 (by decide +kernel) s41
private theorem s43 : I [] 13 := Impossible.stop 1 (by decide +kernel)
private theorem s44 : I [] 7 := Impossible.skip 13 (by decide +kernel) s43
private theorem s45 : I [] 4 := Impossible.skip 7 (by decide +kernel) s44
private theorem s46 : I [] 3 := Impossible.cases (by decide +kernel) s42 s45
private theorem s47 : I [] 2 := Impossible.skip 3 (by decide +kernel) s46
theorem ruled : I [] 2 := s47
#print axioms ruled
end OMA.UnitaryForest.no7
