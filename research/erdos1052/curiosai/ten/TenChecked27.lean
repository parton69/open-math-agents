import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_9_16 : TenRange (tenStates[27]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_16_17 : TenRange (tenStates[27]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_17_20 : TenRange (tenStates[27]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_20_21 : TenRange (tenStates[27]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_21_24 : TenRange (tenStates[27]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_24_25 : TenRange (tenStates[27]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_25_28 : TenRange (tenStates[27]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_28_29 : TenRange (tenStates[27]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_29_32 : TenRange (tenStates[27]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_32_33 : TenRange (tenStates[27]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_33_40 : TenRange (tenStates[27]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_40_80 : TenRange (tenStates[27]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_80_120 : TenRange (tenStates[27]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_120_160 : TenRange (tenStates[27]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_160_200 : TenRange (tenStates[27]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_200_240 : TenRange (tenStates[27]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_240_280 : TenRange (tenStates[27]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_280_320 : TenRange (tenStates[27]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_320_360 : TenRange (tenStates[27]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_360_400 : TenRange (tenStates[27]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_400_440 : TenRange (tenStates[27]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_440_480 : TenRange (tenStates[27]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_480_520 : TenRange (tenStates[27]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_520_560 : TenRange (tenStates[27]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_27_560_599 : TenRange (tenStates[27]!) 560 599 := tenRange_of_all (by decide +kernel)

theorem cases_27 : TenRange (tenStates[27]!) 9 599 := tenRange_join case_27_9_16 (tenRange_join case_27_16_17 (tenRange_join case_27_17_20 (tenRange_join case_27_20_21 (tenRange_join case_27_21_24 (tenRange_join case_27_24_25 (tenRange_join case_27_25_28 (tenRange_join case_27_28_29 (tenRange_join case_27_29_32 (tenRange_join case_27_32_33 (tenRange_join case_27_33_40 (tenRange_join case_27_40_80 (tenRange_join case_27_80_120 (tenRange_join case_27_120_160 (tenRange_join case_27_160_200 (tenRange_join case_27_200_240 (tenRange_join case_27_240_280 (tenRange_join case_27_280_320 (tenRange_join case_27_320_360 (tenRange_join case_27_360_400 (tenRange_join case_27_400_440 (tenRange_join case_27_440_480 (tenRange_join case_27_480_520 (tenRange_join case_27_520_560 (case_27_560_599))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_27
