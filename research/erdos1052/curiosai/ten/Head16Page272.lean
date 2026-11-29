import PageCertificate
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem head16page272 : ([286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301] : List ℕ).all ((strongStart zeroState 16).childOkay 5)=true := by decide +kernel
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.head16page272
