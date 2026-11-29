import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound512XrootL78H94 : ChildRange (strongStart zeroState 512) 5 78 94 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
