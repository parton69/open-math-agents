import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_9_16 : TenRange (tenStates[9]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_16_17 : TenRange (tenStates[9]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_17_20 : TenRange (tenStates[9]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_20_21 : TenRange (tenStates[9]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_21_24 : TenRange (tenStates[9]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_24_25 : TenRange (tenStates[9]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_25_28 : TenRange (tenStates[9]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_28_29 : TenRange (tenStates[9]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_29_32 : TenRange (tenStates[9]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_32_33 : TenRange (tenStates[9]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_33_40 : TenRange (tenStates[9]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_40_80 : TenRange (tenStates[9]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_80_120 : TenRange (tenStates[9]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_120_160 : TenRange (tenStates[9]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_160_200 : TenRange (tenStates[9]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_200_240 : TenRange (tenStates[9]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_240_280 : TenRange (tenStates[9]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_280_320 : TenRange (tenStates[9]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_320_360 : TenRange (tenStates[9]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_360_400 : TenRange (tenStates[9]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_400_440 : TenRange (tenStates[9]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_440_480 : TenRange (tenStates[9]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_480_520 : TenRange (tenStates[9]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_520_560 : TenRange (tenStates[9]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_560_600 : TenRange (tenStates[9]!) 560 600 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_600_640 : TenRange (tenStates[9]!) 600 640 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_640_680 : TenRange (tenStates[9]!) 640 680 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_680_720 : TenRange (tenStates[9]!) 680 720 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_9_720_739 : TenRange (tenStates[9]!) 720 739 := tenRange_of_all (by decide +kernel)

theorem cases_9 : TenRange (tenStates[9]!) 9 739 := tenRange_join case_9_9_16 (tenRange_join case_9_16_17 (tenRange_join case_9_17_20 (tenRange_join case_9_20_21 (tenRange_join case_9_21_24 (tenRange_join case_9_24_25 (tenRange_join case_9_25_28 (tenRange_join case_9_28_29 (tenRange_join case_9_29_32 (tenRange_join case_9_32_33 (tenRange_join case_9_33_40 (tenRange_join case_9_40_80 (tenRange_join case_9_80_120 (tenRange_join case_9_120_160 (tenRange_join case_9_160_200 (tenRange_join case_9_200_240 (tenRange_join case_9_240_280 (tenRange_join case_9_280_320 (tenRange_join case_9_320_360 (tenRange_join case_9_360_400 (tenRange_join case_9_400_440 (tenRange_join case_9_440_480 (tenRange_join case_9_480_520 (tenRange_join case_9_520_560 (tenRange_join case_9_560_600 (tenRange_join case_9_600_640 (tenRange_join case_9_640_680 (tenRange_join case_9_680_720 (case_9_720_739))))))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_9
