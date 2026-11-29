import PageCertificate
namespace OMA.ComponentSearch
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem head28page240 : ([254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269] : List ℕ).all ((strongStart zeroState 28).childOkay 5)=true := by decide +kernel
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.head28page240
