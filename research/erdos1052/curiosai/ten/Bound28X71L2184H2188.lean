import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound28X71L2184H2188 : ChildRange ((strongStart zeroState 28).advance 71) 4 2184 2188 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
