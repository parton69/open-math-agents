import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_9_16 : TenRange (tenStates[18]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_16_17 : TenRange (tenStates[18]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_17_20 : TenRange (tenStates[18]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_20_21 : TenRange (tenStates[18]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_21_24 : TenRange (tenStates[18]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_24_25 : TenRange (tenStates[18]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_25_28 : TenRange (tenStates[18]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_28_29 : TenRange (tenStates[18]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_29_32 : TenRange (tenStates[18]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_32_33 : TenRange (tenStates[18]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_33_40 : TenRange (tenStates[18]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_40_80 : TenRange (tenStates[18]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_80_120 : TenRange (tenStates[18]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_120_160 : TenRange (tenStates[18]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_160_200 : TenRange (tenStates[18]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_200_240 : TenRange (tenStates[18]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_240_280 : TenRange (tenStates[18]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_280_320 : TenRange (tenStates[18]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_320_360 : TenRange (tenStates[18]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_360_400 : TenRange (tenStates[18]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_400_440 : TenRange (tenStates[18]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_440_480 : TenRange (tenStates[18]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_480_520 : TenRange (tenStates[18]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_520_560 : TenRange (tenStates[18]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_560_600 : TenRange (tenStates[18]!) 560 600 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_600_640 : TenRange (tenStates[18]!) 600 640 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_640_680 : TenRange (tenStates[18]!) 640 680 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_18_680_695 : TenRange (tenStates[18]!) 680 695 := tenRange_of_all (by decide +kernel)

theorem cases_18 : TenRange (tenStates[18]!) 9 695 := tenRange_join case_18_9_16 (tenRange_join case_18_16_17 (tenRange_join case_18_17_20 (tenRange_join case_18_20_21 (tenRange_join case_18_21_24 (tenRange_join case_18_24_25 (tenRange_join case_18_25_28 (tenRange_join case_18_28_29 (tenRange_join case_18_29_32 (tenRange_join case_18_32_33 (tenRange_join case_18_33_40 (tenRange_join case_18_40_80 (tenRange_join case_18_80_120 (tenRange_join case_18_120_160 (tenRange_join case_18_160_200 (tenRange_join case_18_200_240 (tenRange_join case_18_240_280 (tenRange_join case_18_280_320 (tenRange_join case_18_320_360 (tenRange_join case_18_360_400 (tenRange_join case_18_400_440 (tenRange_join case_18_440_480 (tenRange_join case_18_480_520 (tenRange_join case_18_520_560 (tenRange_join case_18_560_600 (tenRange_join case_18_600_640 (tenRange_join case_18_640_680 (case_18_680_695)))))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_18
