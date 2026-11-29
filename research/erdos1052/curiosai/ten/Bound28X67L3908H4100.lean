import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound28X67L3908H4100 : ChildRange ((strongStart zeroState 28).advance 67) 4 3908 4100 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
