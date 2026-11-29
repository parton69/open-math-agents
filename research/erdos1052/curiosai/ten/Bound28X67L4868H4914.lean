import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound28X67L4868H4914 : ChildRange ((strongStart zeroState 28).advance 67) 4 4868 4914 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
