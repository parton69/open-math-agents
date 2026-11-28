import KernelRanges

/-! Disjoint arithmetic checks for fixed even exponents. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_8_16 : RangeChecked check19 8 16 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_16_17 : RangeChecked check19 16 17 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_17_23 : RangeChecked check19 17 23 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_23_28 : RangeChecked check19 23 28 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_28_32 : RangeChecked check19 28 32 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_32_40 : RangeChecked check19 32 40 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_40_44 : RangeChecked check19 40 44 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_44_64 : RangeChecked check19 44 64 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_64_82 : RangeChecked check19 64 82 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_82_92 : RangeChecked check19 82 92 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_92_96 : RangeChecked check19 92 96 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_96_104 : RangeChecked check19 96 104 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_104_116 : RangeChecked check19 104 116 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_116_145 : RangeChecked check19 116 145 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_145_150 : RangeChecked check19 145 150 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_150_256 : RangeChecked check19 150 256 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_256_292 : RangeChecked check19 256 292 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checks19_292_297 : RangeChecked check19 292 297 :=
  rangeChecked_of_all (by decide +kernel)

theorem checks19_all : RangeChecked check19 8 297 :=
  (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join (rangeChecked_join checks19_8_16 checks19_16_17) (rangeChecked_join checks19_17_23 checks19_23_28)) (rangeChecked_join (rangeChecked_join checks19_28_32 checks19_32_40) (rangeChecked_join checks19_40_44 checks19_44_64))) (rangeChecked_join (rangeChecked_join (rangeChecked_join checks19_64_82 checks19_82_92) (rangeChecked_join checks19_92_96 checks19_96_104)) (rangeChecked_join (rangeChecked_join checks19_104_116 checks19_116_145) (rangeChecked_join checks19_145_150 checks19_150_256)))) (rangeChecked_join checks19_256_292 checks19_292_297))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.checks19_all
