import BoundedPages
import Bound28X73L74H266
import Bound28X73L266H458
import Bound28X73L458H650
import Bound28X73L650H842
import Bound28X73L842H1034
import Bound28X73L1034H1226
import Bound28X73L1226H1370

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed28X73 : ((strongStart zeroState 28).advance 73).verified 5=true := verified_interval (lo:=74) (hi:=1370) (by decide +kernel) (childRange_join (childRange_join Bound28X73L74H266 (childRange_join Bound28X73L266H458 Bound28X73L458H650)) (childRange_join (childRange_join Bound28X73L650H842 Bound28X73L842H1034) (childRange_join Bound28X73L1034H1226 Bound28X73L1226H1370)))
end OMA.ComponentSearch
