import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_9_16 : TenRange (tenStates[10]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_16_17 : TenRange (tenStates[10]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_17_20 : TenRange (tenStates[10]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_20_21 : TenRange (tenStates[10]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_21_24 : TenRange (tenStates[10]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_24_25 : TenRange (tenStates[10]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_25_28 : TenRange (tenStates[10]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_28_29 : TenRange (tenStates[10]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_29_32 : TenRange (tenStates[10]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_32_33 : TenRange (tenStates[10]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_33_40 : TenRange (tenStates[10]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_40_80 : TenRange (tenStates[10]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_80_120 : TenRange (tenStates[10]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_120_160 : TenRange (tenStates[10]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_160_200 : TenRange (tenStates[10]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_200_240 : TenRange (tenStates[10]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_240_280 : TenRange (tenStates[10]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_280_320 : TenRange (tenStates[10]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_320_360 : TenRange (tenStates[10]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_360_400 : TenRange (tenStates[10]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_400_440 : TenRange (tenStates[10]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_440_480 : TenRange (tenStates[10]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_10_480_484 : TenRange (tenStates[10]!) 480 484 := tenRange_of_all (by decide +kernel)

theorem cases_10 : TenRange (tenStates[10]!) 9 484 := tenRange_join case_10_9_16 (tenRange_join case_10_16_17 (tenRange_join case_10_17_20 (tenRange_join case_10_20_21 (tenRange_join case_10_21_24 (tenRange_join case_10_24_25 (tenRange_join case_10_25_28 (tenRange_join case_10_28_29 (tenRange_join case_10_29_32 (tenRange_join case_10_32_33 (tenRange_join case_10_33_40 (tenRange_join case_10_40_80 (tenRange_join case_10_80_120 (tenRange_join case_10_120_160 (tenRange_join case_10_160_200 (tenRange_join case_10_200_240 (tenRange_join case_10_240_280 (tenRange_join case_10_280_320 (tenRange_join case_10_320_360 (tenRange_join case_10_360_400 (tenRange_join case_10_400_440 (tenRange_join case_10_440_480 (case_10_480_484))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_10
