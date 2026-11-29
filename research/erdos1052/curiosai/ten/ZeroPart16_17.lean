import BoundedPages
import Head16Page0
import Head16Page16
import Head16Page32
import Closed16Page48
import Head16Page64
import Head16Page80
import Head16Page96
import Head16Page112
import Head16Page128
import Head16Page144
import Head16Page160
import Head16Page176
import Head16Page192
import Head16Page208
import Head16Page224
import Head16Page240
import Head16Page256
import Head16Page272
import Head16Page288
import Head16Page304

/-! Verified interval in the ten-odd-prime component search. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem zeroPart16 : ZeroRange 16 17 := zeroSingle (strong_start_valid (verified_interval (lo:=14) (hi:=323) (by decide +kernel) (childRange_join (childRange_join (childRange_join (childRange_join (childRange_all (lo:=14) (hi:=30) head16page0) (childRange_all (lo:=30) (hi:=46) head16page16)) (childRange_join (childRange_all (lo:=46) (hi:=62) head16page32) (childRange_join Closed16Page48 (childRange_all (lo:=78) (hi:=94) head16page64)))) (childRange_join (childRange_join (childRange_all (lo:=94) (hi:=110) head16page80) (childRange_all (lo:=110) (hi:=126) head16page96)) (childRange_join (childRange_all (lo:=126) (hi:=142) head16page112) (childRange_join (childRange_all (lo:=142) (hi:=158) head16page128) (childRange_all (lo:=158) (hi:=174) head16page144))))) (childRange_join (childRange_join (childRange_join (childRange_all (lo:=174) (hi:=190) head16page160) (childRange_all (lo:=190) (hi:=206) head16page176)) (childRange_join (childRange_all (lo:=206) (hi:=222) head16page192) (childRange_join (childRange_all (lo:=222) (hi:=238) head16page208) (childRange_all (lo:=238) (hi:=254) head16page224)))) (childRange_join (childRange_join (childRange_all (lo:=254) (hi:=270) head16page240) (childRange_all (lo:=270) (hi:=286) head16page256)) (childRange_join (childRange_all (lo:=286) (hi:=302) head16page272) (childRange_join (childRange_all (lo:=302) (hi:=318) head16page288) (childRange_all (lo:=318) (hi:=323) head16page304))))))))
end OMA.ComponentSearch
