import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X73L458H650 : ChildRange ((strongStart zeroState 20).advance 73) 4 458 650 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
