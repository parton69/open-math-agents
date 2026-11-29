import BoundedPages
import Closed488Xroot

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem zeroPart488 : ZeroRange 488 489 := zeroSingle (strong_start_valid (Closed488Xroot))
end OMA.ComponentSearch
