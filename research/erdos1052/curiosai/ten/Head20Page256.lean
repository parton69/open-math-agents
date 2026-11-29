import PageCertificate
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem head20page256 : ([270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285] : List ℕ).all ((strongStart zeroState 20).childOkay 5)=true := by decide +kernel
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.head20page256
