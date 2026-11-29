import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_9_16 : TenRange (tenStates[7]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_16_17 : TenRange (tenStates[7]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_17_20 : TenRange (tenStates[7]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_20_21 : TenRange (tenStates[7]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_21_24 : TenRange (tenStates[7]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_24_25 : TenRange (tenStates[7]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_25_28 : TenRange (tenStates[7]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_28_29 : TenRange (tenStates[7]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_29_32 : TenRange (tenStates[7]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_32_33 : TenRange (tenStates[7]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_33_40 : TenRange (tenStates[7]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_40_80 : TenRange (tenStates[7]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_80_120 : TenRange (tenStates[7]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_120_160 : TenRange (tenStates[7]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_160_200 : TenRange (tenStates[7]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_200_240 : TenRange (tenStates[7]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_240_280 : TenRange (tenStates[7]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_280_320 : TenRange (tenStates[7]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_320_360 : TenRange (tenStates[7]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_360_400 : TenRange (tenStates[7]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_400_440 : TenRange (tenStates[7]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_440_480 : TenRange (tenStates[7]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_480_520 : TenRange (tenStates[7]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_520_560 : TenRange (tenStates[7]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_560_600 : TenRange (tenStates[7]!) 560 600 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_600_640 : TenRange (tenStates[7]!) 600 640 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_7_640_662 : TenRange (tenStates[7]!) 640 662 := tenRange_of_all (by decide +kernel)

theorem cases_7 : TenRange (tenStates[7]!) 9 662 := tenRange_join case_7_9_16 (tenRange_join case_7_16_17 (tenRange_join case_7_17_20 (tenRange_join case_7_20_21 (tenRange_join case_7_21_24 (tenRange_join case_7_24_25 (tenRange_join case_7_25_28 (tenRange_join case_7_28_29 (tenRange_join case_7_29_32 (tenRange_join case_7_32_33 (tenRange_join case_7_33_40 (tenRange_join case_7_40_80 (tenRange_join case_7_80_120 (tenRange_join case_7_120_160 (tenRange_join case_7_160_200 (tenRange_join case_7_200_240 (tenRange_join case_7_240_280 (tenRange_join case_7_280_320 (tenRange_join case_7_320_360 (tenRange_join case_7_360_400 (tenRange_join case_7_400_440 (tenRange_join case_7_440_480 (tenRange_join case_7_480_520 (tenRange_join case_7_520_560 (tenRange_join case_7_560_600 (tenRange_join case_7_600_640 (case_7_640_662))))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_7
