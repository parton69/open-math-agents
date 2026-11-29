import TenRange

/-! Disjoint kernel computations for one of the admissible four-component prefixes. -/
namespace OMA.ComponentSearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_9_16 : TenRange (tenStates[17]!) 9 16 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_16_17 : TenRange (tenStates[17]!) 16 17 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_17_20 : TenRange (tenStates[17]!) 17 20 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_20_21 : TenRange (tenStates[17]!) 20 21 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_21_24 : TenRange (tenStates[17]!) 21 24 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_24_25 : TenRange (tenStates[17]!) 24 25 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_25_28 : TenRange (tenStates[17]!) 25 28 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_28_29 : TenRange (tenStates[17]!) 28 29 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_29_32 : TenRange (tenStates[17]!) 29 32 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_32_33 : TenRange (tenStates[17]!) 32 33 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_33_40 : TenRange (tenStates[17]!) 33 40 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_40_80 : TenRange (tenStates[17]!) 40 80 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_80_120 : TenRange (tenStates[17]!) 80 120 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_120_160 : TenRange (tenStates[17]!) 120 160 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_160_200 : TenRange (tenStates[17]!) 160 200 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_200_240 : TenRange (tenStates[17]!) 200 240 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_240_280 : TenRange (tenStates[17]!) 240 280 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_280_320 : TenRange (tenStates[17]!) 280 320 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_320_360 : TenRange (tenStates[17]!) 320 360 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_360_400 : TenRange (tenStates[17]!) 360 400 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_400_440 : TenRange (tenStates[17]!) 400 440 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_440_480 : TenRange (tenStates[17]!) 440 480 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_480_520 : TenRange (tenStates[17]!) 480 520 := tenRange_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem case_17_520_547 : TenRange (tenStates[17]!) 520 547 := tenRange_of_all (by decide +kernel)

theorem cases_17 : TenRange (tenStates[17]!) 9 547 := tenRange_join case_17_9_16 (tenRange_join case_17_16_17 (tenRange_join case_17_17_20 (tenRange_join case_17_20_21 (tenRange_join case_17_21_24 (tenRange_join case_17_24_25 (tenRange_join case_17_25_28 (tenRange_join case_17_28_29 (tenRange_join case_17_29_32 (tenRange_join case_17_32_33 (tenRange_join case_17_33_40 (tenRange_join case_17_40_80 (tenRange_join case_17_80_120 (tenRange_join case_17_120_160 (tenRange_join case_17_160_200 (tenRange_join case_17_200_240 (tenRange_join case_17_240_280 (tenRange_join case_17_280_320 (tenRange_join case_17_320_360 (tenRange_join case_17_360_400 (tenRange_join case_17_400_440 (tenRange_join case_17_440_480 (tenRange_join case_17_480_520 (case_17_520_547)))))))))))))))))))))))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cases_17
