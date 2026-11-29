import PageCertificate
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem head16page144 : ([158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173] : List ℕ).all ((strongStart zeroState 16).childOkay 5)=true := by decide +kernel
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.head16page144
