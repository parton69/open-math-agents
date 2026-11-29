import ZeroRange
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem zeroPart518 : ZeroRange 518 519 := zeroStrong (strongRange_of_all (by decide +kernel))
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.zeroPart518
