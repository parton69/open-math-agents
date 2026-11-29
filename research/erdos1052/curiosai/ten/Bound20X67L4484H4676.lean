import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X67L4484H4676 : ChildRange ((strongStart zeroState 20).advance 67) 4 4484 4676 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
