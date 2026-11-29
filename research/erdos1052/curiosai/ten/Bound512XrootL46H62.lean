import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound512XrootL46H62 : ChildRange (strongStart zeroState 512) 5 46 62 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
