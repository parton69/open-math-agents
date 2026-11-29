import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X71L1992H2184 : ChildRange ((strongStart zeroState 20).advance 71) 4 1992 2184 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
