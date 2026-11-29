import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_9_16 : TenRange (tenStates[21]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_16_17 : TenRange (tenStates[21]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_17_20 : TenRange (tenStates[21]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_20_21 : TenRange (tenStates[21]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_21_24 : TenRange (tenStates[21]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_24_25 : TenRange (tenStates[21]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_25_28 : TenRange (tenStates[21]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_28_29 : TenRange (tenStates[21]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_29_32 : TenRange (tenStates[21]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_32_33 : TenRange (tenStates[21]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_33_40 : TenRange (tenStates[21]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_40_80 : TenRange (tenStates[21]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_80_120 : TenRange (tenStates[21]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_120_160 : TenRange (tenStates[21]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_160_200 : TenRange (tenStates[21]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_200_240 : TenRange (tenStates[21]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_240_280 : TenRange (tenStates[21]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_280_320 : TenRange (tenStates[21]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_320_360 : TenRange (tenStates[21]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_360_400 : TenRange (tenStates[21]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_400_440 : TenRange (tenStates[21]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_440_480 : TenRange (tenStates[21]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_480_520 : TenRange (tenStates[21]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_21_520_547 : TenRange (tenStates[21]!) 520 547 := tenRange_of_all (by decide +kernel)

theorem cases_21 : TenRange (tenStates[21]!) 9 547 := tenRange_join case_21_9_16 (tenRange_join case_21_16_17 (tenRange_join case_21_17_20 (tenRange_join case_21_20_21 (tenRange_join case_21_21_24 (tenRange_join case_21_24_25 (tenRange_join case_21_25_28 (tenRange_join case_21_28_29 (tenRange_join case_21_29_32 (tenRange_join case_21_32_33 (tenRange_join case_21_33_40 (tenRange_join case_21_40_80 (tenRange_join case_21_80_120 (tenRange_join case_21_120_160 (tenRange_join case_21_160_200 (tenRange_join case_21_200_240 (tenRange_join case_21_240_280 (tenRange_join case_21_280_320 (tenRange_join case_21_320_360 (tenRange_join case_21_360_400 (tenRange_join case_21_400_440 (tenRange_join case_21_440_480 (tenRange_join case_21_480_520 (case_21_520_547)))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_21
