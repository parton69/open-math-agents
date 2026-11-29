import BoundedPages
import Closed512Xroot

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem zeroPart512 : ZeroRange 512 513 := zeroSingle (strong_start_valid (Closed512Xroot))
end OMA.ComponentSearch
