import OptimalPositive

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOptimalPositive

theorem positive_statement_guard
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend : e + h * s < d)
    (hslo : 2 ≤ s) (hqmod : p ∣ q - s)
    (hemod : p ∣ d * (s + 1) - e) (hE0 : 0 < E) :
    368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5 :=
  WeirdAbundance.OptimalPositive.positive_optimal M d p q E h s e
    hM hd hdM hp hqp hE hh hrem0 hremq he0 hed hend hslo hqmod hemod hE0

#print axioms WeirdAbundance.OptimalPositive.large_ell_bound
#print axioms WeirdAbundance.OptimalPositive.transfer_bound
#print axioms WeirdAbundance.OptimalPositive.positive_optimal
#print axioms positive_statement_guard

end AuditOptimalPositive
