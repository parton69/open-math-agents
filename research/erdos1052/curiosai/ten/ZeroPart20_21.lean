import BoundedPages
import Head20Page0
import Head20Page16
import Head20Page32
import Closed20Page48
import Head20Page64
import Head20Page80
import Head20Page96
import Head20Page112
import Head20Page128
import Head20Page144
import Head20Page160
import Head20Page176
import Head20Page192
import Head20Page208
import Head20Page224
import Head20Page240
import Head20Page256
import Head20Page272

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem zeroPart20 : ZeroRange 20 21 := zeroSingle (strong_start_valid (verified_interval (lo:=14) (hi:=290) (by decide +kernel) (childRange_join (childRange_join (childRange_join (childRange_join (childRange_all (lo:=14) (hi:=30) head20page0) (childRange_all (lo:=30) (hi:=46) head20page16)) (childRange_join (childRange_all (lo:=46) (hi:=62) head20page32) Closed20Page48)) (childRange_join (childRange_join (childRange_all (lo:=78) (hi:=94) head20page64) (childRange_all (lo:=94) (hi:=110) head20page80)) (childRange_join (childRange_all (lo:=110) (hi:=126) head20page96) (childRange_join (childRange_all (lo:=126) (hi:=142) head20page112) (childRange_all (lo:=142) (hi:=158) head20page128))))) (childRange_join (childRange_join (childRange_join (childRange_all (lo:=158) (hi:=174) head20page144) (childRange_all (lo:=174) (hi:=190) head20page160)) (childRange_join (childRange_all (lo:=190) (hi:=206) head20page176) (childRange_all (lo:=206) (hi:=222) head20page192))) (childRange_join (childRange_join (childRange_all (lo:=222) (hi:=238) head20page208) (childRange_all (lo:=238) (hi:=254) head20page224)) (childRange_join (childRange_all (lo:=254) (hi:=270) head20page240) (childRange_join (childRange_all (lo:=270) (hi:=286) head20page256) (childRange_all (lo:=286) (hi:=290) head20page272))))))))
end OMA.ComponentSearch
