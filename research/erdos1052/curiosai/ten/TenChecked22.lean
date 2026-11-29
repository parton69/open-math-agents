import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_9_16 : TenRange (tenStates[22]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_16_17 : TenRange (tenStates[22]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_17_20 : TenRange (tenStates[22]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_20_21 : TenRange (tenStates[22]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_21_24 : TenRange (tenStates[22]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_24_25 : TenRange (tenStates[22]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_25_28 : TenRange (tenStates[22]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_28_29 : TenRange (tenStates[22]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_29_32 : TenRange (tenStates[22]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_32_33 : TenRange (tenStates[22]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_33_40 : TenRange (tenStates[22]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_40_80 : TenRange (tenStates[22]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_80_120 : TenRange (tenStates[22]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_120_160 : TenRange (tenStates[22]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_160_200 : TenRange (tenStates[22]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_200_240 : TenRange (tenStates[22]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_240_280 : TenRange (tenStates[22]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_280_320 : TenRange (tenStates[22]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_320_360 : TenRange (tenStates[22]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_360_400 : TenRange (tenStates[22]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_400_440 : TenRange (tenStates[22]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_440_480 : TenRange (tenStates[22]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_22_480_484 : TenRange (tenStates[22]!) 480 484 := tenRange_of_all (by decide +kernel)

theorem cases_22 : TenRange (tenStates[22]!) 9 484 := tenRange_join case_22_9_16 (tenRange_join case_22_16_17 (tenRange_join case_22_17_20 (tenRange_join case_22_20_21 (tenRange_join case_22_21_24 (tenRange_join case_22_24_25 (tenRange_join case_22_25_28 (tenRange_join case_22_28_29 (tenRange_join case_22_29_32 (tenRange_join case_22_32_33 (tenRange_join case_22_33_40 (tenRange_join case_22_40_80 (tenRange_join case_22_80_120 (tenRange_join case_22_120_160 (tenRange_join case_22_160_200 (tenRange_join case_22_200_240 (tenRange_join case_22_240_280 (tenRange_join case_22_280_320 (tenRange_join case_22_320_360 (tenRange_join case_22_360_400 (tenRange_join case_22_400_440 (tenRange_join case_22_440_480 (case_22_480_484))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_22
