import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X67L1604H1796 : ChildRange ((strongStart zeroState 16).advance 67) 4 1604 1796 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
