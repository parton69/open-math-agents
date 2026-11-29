import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X71L840H1032 : ChildRange ((strongStart zeroState 20).advance 71) 4 840 1032 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
