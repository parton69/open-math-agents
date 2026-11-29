import BoundedPages
import Bound16X73L74H266
import Bound16X73L266H458
import Bound16X73L458H650
import Bound16X73L650H842
import Bound16X73L842H1034
import Bound16X73L1034H1226
import Bound16X73L1226H1418
import Bound16X73L1418H1610
import Bound16X73L1610H1623

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed16X73 : ((strongStart zeroState 16).advance 73).verified 5=true := verified_interval (lo:=74) (hi:=1623) (by decide +kernel) (childRange_join (childRange_join (childRange_join Bound16X73L74H266 Bound16X73L266H458) (childRange_join Bound16X73L458H650 Bound16X73L650H842)) (childRange_join (childRange_join Bound16X73L842H1034 Bound16X73L1034H1226) (childRange_join Bound16X73L1226H1418 (childRange_join Bound16X73L1418H1610 Bound16X73L1610H1623))))
end OMA.ComponentSearch
