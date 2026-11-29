import BoundedPages
import Bound16X71L72H264
import Bound16X71L264H456
import Bound16X71L456H648
import Bound16X71L648H840
import Bound16X71L840H1032
import Bound16X71L1032H1224
import Bound16X71L1224H1416
import Bound16X71L1416H1608
import Bound16X71L1608H1800
import Bound16X71L1800H1992
import Bound16X71L1992H2184
import Bound16X71L2184H2247

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed16X71 : ((strongStart zeroState 16).advance 71).verified 5=true := verified_interval (lo:=72) (hi:=2247) (by decide +kernel) (childRange_join (childRange_join (childRange_join Bound16X71L72H264 (childRange_join Bound16X71L264H456 Bound16X71L456H648)) (childRange_join Bound16X71L648H840 (childRange_join Bound16X71L840H1032 Bound16X71L1032H1224))) (childRange_join (childRange_join Bound16X71L1224H1416 (childRange_join Bound16X71L1416H1608 Bound16X71L1608H1800)) (childRange_join Bound16X71L1800H1992 (childRange_join Bound16X71L1992H2184 Bound16X71L2184H2247))))
end OMA.ComponentSearch
