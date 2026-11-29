import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X67L1604H1700 : ChildRange ((strongStart zeroState 20).advance 67) 4 1604 1700 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
