import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_9_16 : TenRange (tenStates[15]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_16_17 : TenRange (tenStates[15]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_17_20 : TenRange (tenStates[15]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_20_21 : TenRange (tenStates[15]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_21_24 : TenRange (tenStates[15]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_24_25 : TenRange (tenStates[15]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_25_28 : TenRange (tenStates[15]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_28_29 : TenRange (tenStates[15]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_29_32 : TenRange (tenStates[15]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_32_33 : TenRange (tenStates[15]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_33_40 : TenRange (tenStates[15]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_40_80 : TenRange (tenStates[15]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_80_120 : TenRange (tenStates[15]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_120_160 : TenRange (tenStates[15]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_160_200 : TenRange (tenStates[15]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_200_240 : TenRange (tenStates[15]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_240_280 : TenRange (tenStates[15]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_280_320 : TenRange (tenStates[15]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_320_360 : TenRange (tenStates[15]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_360_400 : TenRange (tenStates[15]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_400_440 : TenRange (tenStates[15]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_440_480 : TenRange (tenStates[15]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_480_520 : TenRange (tenStates[15]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_520_560 : TenRange (tenStates[15]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_560_600 : TenRange (tenStates[15]!) 560 600 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_600_640 : TenRange (tenStates[15]!) 600 640 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_640_680 : TenRange (tenStates[15]!) 640 680 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_680_720 : TenRange (tenStates[15]!) 680 720 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_15_720_759 : TenRange (tenStates[15]!) 720 759 := tenRange_of_all (by decide +kernel)

theorem cases_15 : TenRange (tenStates[15]!) 9 759 := tenRange_join case_15_9_16 (tenRange_join case_15_16_17 (tenRange_join case_15_17_20 (tenRange_join case_15_20_21 (tenRange_join case_15_21_24 (tenRange_join case_15_24_25 (tenRange_join case_15_25_28 (tenRange_join case_15_28_29 (tenRange_join case_15_29_32 (tenRange_join case_15_32_33 (tenRange_join case_15_33_40 (tenRange_join case_15_40_80 (tenRange_join case_15_80_120 (tenRange_join case_15_120_160 (tenRange_join case_15_160_200 (tenRange_join case_15_200_240 (tenRange_join case_15_240_280 (tenRange_join case_15_280_320 (tenRange_join case_15_320_360 (tenRange_join case_15_360_400 (tenRange_join case_15_400_440 (tenRange_join case_15_440_480 (tenRange_join case_15_480_520 (tenRange_join case_15_520_560 (tenRange_join case_15_560_600 (tenRange_join case_15_600_640 (tenRange_join case_15_640_680 (tenRange_join case_15_680_720 (case_15_720_759))))))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_15
