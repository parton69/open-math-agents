import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X67L1700H1796 : ChildRange ((strongStart zeroState 20).advance 67) 4 1700 1796 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
