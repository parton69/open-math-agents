import BoundedPages
import Bound28X67L68H260
import Bound28X67L260H452
import Bound28X67L452H644
import Bound28X67L644H836
import Bound28X67L836H1028
import Bound28X67L1028H1220
import Bound28X67L1220H1412
import Bound28X67L1412H1604
import Bound28X67L1604H1796
import Bound28X67L1796H1988
import Bound28X67L1988H2180
import Bound28X67L2180H2372
import Bound28X67L2372H2564
import Bound28X67L2564H2756
import Bound28X67L2756H2948
import Bound28X67L2948H3140
import Bound28X67L3140H3332
import Bound28X67L3332H3524
import Bound28X67L3524H3716
import Bound28X67L3716H3908
import Bound28X67L3908H4100
import Bound28X67L4100H4292
import Bound28X67L4292H4484
import Bound28X67L4484H4676
import Bound28X67L4676H4868
import Bound28X67L4868H4914

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Closed28X67 : ((strongStart zeroState 28).advance 67).verified 5=true := verified_interval (lo:=68) (hi:=4914) (by decide +kernel) (childRange_join (childRange_join (childRange_join (childRange_join Bound28X67L68H260 (childRange_join Bound28X67L260H452 Bound28X67L452H644)) (childRange_join Bound28X67L644H836 (childRange_join Bound28X67L836H1028 Bound28X67L1028H1220))) (childRange_join (childRange_join Bound28X67L1220H1412 (childRange_join Bound28X67L1412H1604 Bound28X67L1604H1796)) (childRange_join (childRange_join Bound28X67L1796H1988 Bound28X67L1988H2180) (childRange_join Bound28X67L2180H2372 Bound28X67L2372H2564)))) (childRange_join (childRange_join (childRange_join Bound28X67L2564H2756 (childRange_join Bound28X67L2756H2948 Bound28X67L2948H3140)) (childRange_join Bound28X67L3140H3332 (childRange_join Bound28X67L3332H3524 Bound28X67L3524H3716))) (childRange_join (childRange_join Bound28X67L3716H3908 (childRange_join Bound28X67L3908H4100 Bound28X67L4100H4292)) (childRange_join (childRange_join Bound28X67L4292H4484 Bound28X67L4484H4676) (childRange_join Bound28X67L4676H4868 Bound28X67L4868H4914)))))
end OMA.ComponentSearch
