import SquareRootSharpness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditSquareRootSharpness
open WeirdAbundance

theorem core_coefficient_statement_guard (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      (∃ m : ℕ, 1 ≤ m ∧ M = (2 : ℤ) ^ (3 * m) - 1) →
      b * E ^ 2 ≤ a * (M * p * q)) : b ≤ a :=
  SquareRootSharpness.dyadic_model_core_coefficient_lower_bound a b hb huniform

theorem size_coefficient_statement_guard (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      (∃ m : ℕ, 1 ≤ m ∧ M = (2 : ℤ) ^ (3 * m) - 1) →
      b * E ^ 2 ≤ a * ((M + 1) * p * q)) : b ≤ a :=
  SquareRootSharpness.dyadic_model_size_coefficient_lower_bound a b hb huniform

#print axioms WeirdAbundance.SquareRootSharpness.quadratic_deficit_bound
#print axioms WeirdAbundance.SquareRootSharpness.size_upper_bound
#print axioms WeirdAbundance.SquareRootSharpness.rational_margin
#print axioms WeirdAbundance.SquareRootSharpness.family_exceeds_smaller_coefficient
#print axioms WeirdAbundance.SquareRootSharpness.family_core_coefficient_lower_bound
#print axioms WeirdAbundance.SquareRootSharpness.family_size_coefficient_lower_bound
#print axioms WeirdAbundance.SquareRootSharpness.dyadic_model_core_coefficient_lower_bound
#print axioms WeirdAbundance.SquareRootSharpness.dyadic_model_size_coefficient_lower_bound
#print axioms core_coefficient_statement_guard
#print axioms size_coefficient_statement_guard

end AuditSquareRootSharpness
