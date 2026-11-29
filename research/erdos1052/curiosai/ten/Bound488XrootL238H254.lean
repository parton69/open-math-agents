import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound488XrootL238H254 : ChildRange (strongStart zeroState 488) 5 238 254 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
