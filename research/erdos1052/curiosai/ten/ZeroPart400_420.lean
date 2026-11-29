import ZeroRange
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem zeroPart400 : ZeroRange 400 420 := zeroTight (tightRange_of_all (by decide +kernel))
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.zeroPart400
