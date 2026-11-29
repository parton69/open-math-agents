import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X73L1418H1610 : ChildRange ((strongStart zeroState 16).advance 73) 4 1418 1610 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
