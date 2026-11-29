import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound488XrootL126H142 : ChildRange (strongStart zeroState 488) 5 126 142 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
