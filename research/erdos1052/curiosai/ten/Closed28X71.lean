import BoundedPages
import Bound28X71L72H264
import Bound28X71L264H456
import Bound28X71L456H648
import Bound28X71L648H840
import Bound28X71L840H1032
import Bound28X71L1032H1224
import Bound28X71L1224H1416
import Bound28X71L1416H1608
import Bound28X71L1608H1800
import Bound28X71L1800H1992
import Bound28X71L1992H2184
import Bound28X71L2184H2188

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed28X71 : ((strongStart zeroState 28).advance 71).verified 5=true := verified_interval (lo:=72) (hi:=2188) (by decide +kernel) (childRange_join (childRange_join (childRange_join Bound28X71L72H264 (childRange_join Bound28X71L264H456 Bound28X71L456H648)) (childRange_join Bound28X71L648H840 (childRange_join Bound28X71L840H1032 Bound28X71L1032H1224))) (childRange_join (childRange_join Bound28X71L1224H1416 (childRange_join Bound28X71L1416H1608 Bound28X71L1608H1800)) (childRange_join Bound28X71L1800H1992 (childRange_join Bound28X71L1992H2184 Bound28X71L2184H2188))))
end OMA.ComponentSearch
