import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X71L1416H1608 : ChildRange ((strongStart zeroState 16).advance 71) 4 1416 1608 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
