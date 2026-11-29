import BoundedPages
import Bound512XrootL14H30
import Bound512XrootL30H46
import Bound512XrootL46H62
import Bound512XrootL62H78
import Bound512XrootL78H94
import Bound512XrootL94H110
import Bound512XrootL110H126
import Bound512XrootL126H142
import Bound512XrootL142H158
import Bound512XrootL158H174
import Bound512XrootL174H190
import Bound512XrootL190H206
import Bound512XrootL206H222
import Bound512XrootL222H238
import Bound512XrootL238H254
import Bound512XrootL254H258

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed512Xroot : (strongStart zeroState 512).verified 6=true := verified_interval (lo:=14) (hi:=258) (by decide +kernel) (childRange_join (childRange_join (childRange_join (childRange_join Bound512XrootL14H30 Bound512XrootL30H46) (childRange_join Bound512XrootL46H62 Bound512XrootL62H78)) (childRange_join (childRange_join Bound512XrootL78H94 Bound512XrootL94H110) (childRange_join Bound512XrootL110H126 Bound512XrootL126H142))) (childRange_join (childRange_join (childRange_join Bound512XrootL142H158 Bound512XrootL158H174) (childRange_join Bound512XrootL174H190 Bound512XrootL190H206)) (childRange_join (childRange_join Bound512XrootL206H222 Bound512XrootL222H238) (childRange_join Bound512XrootL238H254 Bound512XrootL254H258))))
end OMA.ComponentSearch
