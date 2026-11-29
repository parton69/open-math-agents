import Step

/-! Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.no31
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p≤5 || p%3=1)
private theorem s0 : I [1777, 127, 37, 3, 5, 7, 19] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [1777, 127, 37, 3, 5, 7, 19] 3555 := Impossible.skip 4111 (by decide +kernel) s0
private theorem s2 : I [1777, 127, 37, 3, 5, 7, 19] 1778 := Impossible.skip 3555 (by decide +kernel) s1
private theorem s3 : I [3583, 127, 37, 3, 5, 7, 19] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s4 : I [3583, 127, 37, 3, 5, 7, 19] 3584 := Impossible.skip 4111 (by decide +kernel) s3
private theorem s5 : I [127, 37, 3, 5, 7, 19] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s6 : I [127, 37, 3, 5, 7, 19] 3584 := Impossible.skip 4111 (by decide +kernel) s5
private theorem s7 : I [127, 37, 3, 5, 7, 19] 3583 := Impossible.cases (by decide +kernel) s4 s6
private theorem s8 : I [127, 37, 3, 5, 7, 19] 3555 := Impossible.skip 3583 (by decide +kernel) s7
private theorem s9 : I [127, 37, 3, 5, 7, 19] 1778 := Impossible.skip 3555 (by decide +kernel) s8
private theorem s10 : I [127, 37, 3, 5, 7, 19] 1777 := Impossible.cases (by decide +kernel) s2 s9
private theorem s11 : I [127, 37, 3, 5, 7, 19] 1049 := Impossible.skip 1777 (by decide +kernel) s10
private theorem s12 : I [127, 37, 3, 5, 7, 19] 525 := Impossible.skip 1049 (by decide +kernel) s11
private theorem s13 : I [127, 37, 3, 5, 7, 19] 263 := Impossible.skip 525 (by decide +kernel) s12
private theorem s14 : I [127, 37, 3, 5, 7, 19] 128 := Impossible.move 263 (by decide +kernel) s13
private theorem s15 : I [223, 37, 3, 5, 7, 19] 1783 := Impossible.stop 2 (by decide +kernel)
private theorem s16 : I [223, 37, 3, 5, 7, 19] 893 := Impossible.skip 1783 (by decide +kernel) s15
private theorem s17 : I [223, 37, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s16
private theorem s18 : I [223, 37, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s17
private theorem s19 : I [37, 3, 5, 7, 19] 1785 := Impossible.stop 2 (by decide +kernel)
private theorem s20 : I [37, 3, 5, 7, 19] 893 := Impossible.skip 1785 (by decide +kernel) s19
private theorem s21 : I [37, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s20
private theorem s22 : I [37, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s21
private theorem s23 : I [37, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s18 s22
private theorem s24 : I [37, 3, 5, 7, 19] 128 := Impossible.skip 223 (by decide +kernel) s23
private theorem s25 : I [37, 3, 5, 7, 19] 127 := Impossible.cases (by decide +kernel) s14 s24
private theorem s26 : I [37, 3, 5, 7, 19] 86 := Impossible.skip 127 (by decide +kernel) s25
private theorem s27 : I [37, 3, 5, 7, 19] 38 := Impossible.move 86 (by decide +kernel) s26
private theorem s28 : I [223, 151, 127, 3, 5, 7, 19] 893 := Impossible.stop 2 (by decide +kernel)
private theorem s29 : I [223, 151, 127, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s28
private theorem s30 : I [223, 151, 127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s29
private theorem s31 : I [151, 127, 3, 5, 7, 19] 893 := Impossible.stop 1 (by decide +kernel)
private theorem s32 : I [151, 127, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s31
private theorem s33 : I [151, 127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s32
private theorem s34 : I [151, 127, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s30 s33
private theorem s35 : I [151, 127, 3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s34
private theorem s36 : I [223, 127, 3, 5, 7, 19] 607 := Impossible.stop 2 (by decide +kernel)
private theorem s37 : I [223, 127, 3, 5, 7, 19] 447 := Impossible.skip 607 (by decide +kernel) s36
private theorem s38 : I [223, 127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s37
private theorem s39 : I [127, 3, 5, 7, 19] 607 := Impossible.stop 1 (by decide +kernel)
private theorem s40 : I [127, 3, 5, 7, 19] 447 := Impossible.skip 607 (by decide +kernel) s39
private theorem s41 : I [127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s40
private theorem s42 : I [127, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s38 s41
private theorem s43 : I [127, 3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s42
private theorem s44 : I [127, 3, 5, 7, 19] 151 := Impossible.cases (by decide +kernel) s35 s43
private theorem s45 : I [127, 3, 5, 7, 19] 128 := Impossible.skip 151 (by decide +kernel) s44
private theorem s46 : I [223, 151, 3, 5, 7, 19] 447 := Impossible.stop 2 (by decide +kernel)
private theorem s47 : I [223, 151, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s46
private theorem s48 : I [151, 3, 5, 7, 19] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s49 : I [151, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s48
private theorem s50 : I [151, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s47 s49
private theorem s51 : I [151, 3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s50
private theorem s52 : I [223, 3, 5, 7, 19] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s53 : I [223, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s52
private theorem s54 : I [3, 5, 7, 19] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s55 : I [3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s54
private theorem s56 : I [3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s53 s55
private theorem s57 : I [3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s56
private theorem s58 : I [3, 5, 7, 19] 151 := Impossible.cases (by decide +kernel) s51 s57
private theorem s59 : I [3, 5, 7, 19] 128 := Impossible.skip 151 (by decide +kernel) s58
private theorem s60 : I [3, 5, 7, 19] 127 := Impossible.cases (by decide +kernel) s45 s59
private theorem s61 : I [3, 5, 7, 19] 75 := Impossible.skip 127 (by decide +kernel) s60
private theorem s62 : I [3, 5, 7, 19] 38 := Impossible.skip 75 (by decide +kernel) s61
private theorem s63 : I [3, 5, 7, 19] 37 := Impossible.cases (by decide +kernel) s27 s62
private theorem s64 : I [3, 5, 7, 19] 32 := Impossible.skip 37 (by decide +kernel) s63
theorem ruled : I [3, 5, 7, 19] 32 := s64
#print axioms ruled
end OMA.UnitaryForest.no31
