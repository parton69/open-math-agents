import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound512XrootL222H238 : ChildRange (strongStart zeroState 512) 5 222 238 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
