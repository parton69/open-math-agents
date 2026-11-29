import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X73L1610H1623 : ChildRange ((strongStart zeroState 16).advance 73) 4 1610 1623 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
