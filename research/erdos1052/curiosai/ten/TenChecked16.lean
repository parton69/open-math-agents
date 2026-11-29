import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_9_16 : TenRange (tenStates[16]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_16_17 : TenRange (tenStates[16]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_17_20 : TenRange (tenStates[16]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_20_21 : TenRange (tenStates[16]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_21_24 : TenRange (tenStates[16]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_24_25 : TenRange (tenStates[16]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_25_28 : TenRange (tenStates[16]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_28_29 : TenRange (tenStates[16]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_29_32 : TenRange (tenStates[16]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_32_33 : TenRange (tenStates[16]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_33_40 : TenRange (tenStates[16]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_40_80 : TenRange (tenStates[16]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_80_120 : TenRange (tenStates[16]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_120_160 : TenRange (tenStates[16]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_160_200 : TenRange (tenStates[16]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_200_240 : TenRange (tenStates[16]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_240_280 : TenRange (tenStates[16]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_280_320 : TenRange (tenStates[16]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_320_360 : TenRange (tenStates[16]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_360_400 : TenRange (tenStates[16]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_400_440 : TenRange (tenStates[16]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_440_480 : TenRange (tenStates[16]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_480_520 : TenRange (tenStates[16]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_520_560 : TenRange (tenStates[16]!) 520 560 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_560_600 : TenRange (tenStates[16]!) 560 600 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_600_640 : TenRange (tenStates[16]!) 600 640 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_16_640_675 : TenRange (tenStates[16]!) 640 675 := tenRange_of_all (by decide +kernel)

theorem cases_16 : TenRange (tenStates[16]!) 9 675 := tenRange_join case_16_9_16 (tenRange_join case_16_16_17 (tenRange_join case_16_17_20 (tenRange_join case_16_20_21 (tenRange_join case_16_21_24 (tenRange_join case_16_24_25 (tenRange_join case_16_25_28 (tenRange_join case_16_28_29 (tenRange_join case_16_29_32 (tenRange_join case_16_32_33 (tenRange_join case_16_33_40 (tenRange_join case_16_40_80 (tenRange_join case_16_80_120 (tenRange_join case_16_120_160 (tenRange_join case_16_160_200 (tenRange_join case_16_200_240 (tenRange_join case_16_240_280 (tenRange_join case_16_280_320 (tenRange_join case_16_320_360 (tenRange_join case_16_360_400 (tenRange_join case_16_400_440 (tenRange_join case_16_440_480 (tenRange_join case_16_480_520 (tenRange_join case_16_520_560 (tenRange_join case_16_560_600 (tenRange_join case_16_600_640 (case_16_640_675))))))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_16
