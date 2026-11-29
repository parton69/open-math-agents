import BoundedPages

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound16X67L3716H3908 : ChildRange ((strongStart zeroState 16).advance 67) 4 3716 3908 := childRange_all (by decide +kernel)
end OMA.ComponentSearch
