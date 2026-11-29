import BoundedPages
import Head28Page0
import Head28Page16
import Head28Page32
import Closed28Page48
import Head28Page64
import Head28Page80
import Head28Page96
import Head28Page112
import Head28Page128
import Head28Page144
import Head28Page160
import Head28Page176
import Head28Page192
import Head28Page208
import Head28Page224
import Head28Page240
import Head28Page256
import Head28Page272

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem zeroPart28 : ZeroRange 28 29 := zeroSingle (strong_start_valid (verified_interval (lo:=14) (hi:=290) (by decide +kernel) (childRange_join (childRange_join (childRange_join (childRange_join (childRange_all (lo:=14) (hi:=30) head28page0) (childRange_all (lo:=30) (hi:=46) head28page16)) (childRange_join (childRange_all (lo:=46) (hi:=62) head28page32) Closed28Page48)) (childRange_join (childRange_join (childRange_all (lo:=78) (hi:=94) head28page64) (childRange_all (lo:=94) (hi:=110) head28page80)) (childRange_join (childRange_all (lo:=110) (hi:=126) head28page96) (childRange_join (childRange_all (lo:=126) (hi:=142) head28page112) (childRange_all (lo:=142) (hi:=158) head28page128))))) (childRange_join (childRange_join (childRange_join (childRange_all (lo:=158) (hi:=174) head28page144) (childRange_all (lo:=174) (hi:=190) head28page160)) (childRange_join (childRange_all (lo:=190) (hi:=206) head28page176) (childRange_all (lo:=206) (hi:=222) head28page192))) (childRange_join (childRange_join (childRange_all (lo:=222) (hi:=238) head28page208) (childRange_all (lo:=238) (hi:=254) head28page224)) (childRange_join (childRange_all (lo:=254) (hi:=270) head28page240) (childRange_join (childRange_all (lo:=270) (hi:=286) head28page256) (childRange_all (lo:=286) (hi:=290) head28page272))))))))
end OMA.ComponentSearch
