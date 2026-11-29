import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X71L1032H1224 : ChildRange ((strongStart zeroState 16).advance 71) 4 1032 1224 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
