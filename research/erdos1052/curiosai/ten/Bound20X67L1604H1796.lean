import BoundedPages
import Bound20X67L1604H1700
import Bound20X67L1700H1796

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Bound20X67L1604H1796 : ChildRange ((strongStart zeroState 20).advance 67) 4 1604 1796 := (childRange_join Bound20X67L1604H1700 Bound20X67L1700H1796)
end OMA.ComponentSearch
