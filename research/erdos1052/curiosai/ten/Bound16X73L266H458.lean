import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X73L266H458 : ChildRange ((strongStart zeroState 16).advance 73) 4 266 458 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
