import PageCertificate
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem head16page96 : ([110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] : List ℕ).all ((strongStart zeroState 16).childOkay 5)=true := by decide +kernel
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.head16page96
