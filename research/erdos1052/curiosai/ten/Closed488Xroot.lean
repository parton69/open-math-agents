import BoundedPages
import Bound488XrootL14H30
import Bound488XrootL30H46
import Bound488XrootL46H62
import Bound488XrootL62H78
import Bound488XrootL78H94
import Bound488XrootL94H110
import Bound488XrootL110H126
import Bound488XrootL126H142
import Bound488XrootL142H158
import Bound488XrootL158H174
import Bound488XrootL174H190
import Bound488XrootL190H206
import Bound488XrootL206H222
import Bound488XrootL222H238
import Bound488XrootL238H254
import Bound488XrootL254H258

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed488Xroot : (strongStart zeroState 488).verified 6=true := verified_interval (lo:=14) (hi:=258) (by decide +kernel) (childRange_join (childRange_join (childRange_join (childRange_join Bound488XrootL14H30 Bound488XrootL30H46) (childRange_join Bound488XrootL46H62 Bound488XrootL62H78)) (childRange_join (childRange_join Bound488XrootL78H94 Bound488XrootL94H110) (childRange_join Bound488XrootL110H126 Bound488XrootL126H142))) (childRange_join (childRange_join (childRange_join Bound488XrootL142H158 Bound488XrootL158H174) (childRange_join Bound488XrootL174H190 Bound488XrootL190H206)) (childRange_join (childRange_join Bound488XrootL206H222 Bound488XrootL222H238) (childRange_join Bound488XrootL238H254 Bound488XrootL254H258))))
end OMA.ComponentSearch
