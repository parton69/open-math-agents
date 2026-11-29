import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_9_16 : TenRange (tenStates[23]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_16_17 : TenRange (tenStates[23]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_17_20 : TenRange (tenStates[23]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_20_21 : TenRange (tenStates[23]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_21_24 : TenRange (tenStates[23]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_24_25 : TenRange (tenStates[23]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_25_28 : TenRange (tenStates[23]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_28_29 : TenRange (tenStates[23]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_29_32 : TenRange (tenStates[23]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_32_33 : TenRange (tenStates[23]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_33_40 : TenRange (tenStates[23]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_40_80 : TenRange (tenStates[23]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_80_120 : TenRange (tenStates[23]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_120_160 : TenRange (tenStates[23]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_160_200 : TenRange (tenStates[23]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_200_240 : TenRange (tenStates[23]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_240_280 : TenRange (tenStates[23]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_280_320 : TenRange (tenStates[23]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_320_360 : TenRange (tenStates[23]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_360_400 : TenRange (tenStates[23]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_400_440 : TenRange (tenStates[23]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_440_480 : TenRange (tenStates[23]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_480_520 : TenRange (tenStates[23]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_520_560 : TenRange (tenStates[23]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_560_600 : TenRange (tenStates[23]!) 560 600 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_600_640 : TenRange (tenStates[23]!) 600 640 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_640_680 : TenRange (tenStates[23]!) 640 680 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_680_720 : TenRange (tenStates[23]!) 680 720 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_23_720_749 : TenRange (tenStates[23]!) 720 749 := tenRange_of_all (by decide +kernel)

theorem cases_23 : TenRange (tenStates[23]!) 9 749 := tenRange_join case_23_9_16 (tenRange_join case_23_16_17 (tenRange_join case_23_17_20 (tenRange_join case_23_20_21 (tenRange_join case_23_21_24 (tenRange_join case_23_24_25 (tenRange_join case_23_25_28 (tenRange_join case_23_28_29 (tenRange_join case_23_29_32 (tenRange_join case_23_32_33 (tenRange_join case_23_33_40 (tenRange_join case_23_40_80 (tenRange_join case_23_80_120 (tenRange_join case_23_120_160 (tenRange_join case_23_160_200 (tenRange_join case_23_200_240 (tenRange_join case_23_240_280 (tenRange_join case_23_280_320 (tenRange_join case_23_320_360 (tenRange_join case_23_360_400 (tenRange_join case_23_400_440 (tenRange_join case_23_440_480 (tenRange_join case_23_480_520 (tenRange_join case_23_520_560 (tenRange_join case_23_560_600 (tenRange_join case_23_600_640 (tenRange_join case_23_640_680 (tenRange_join case_23_680_720 (case_23_720_749))))))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_23
