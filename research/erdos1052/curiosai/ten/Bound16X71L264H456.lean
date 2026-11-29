import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X71L264H456 : ChildRange ((strongStart zeroState 16).advance 71) 4 264 456 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
