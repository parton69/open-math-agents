import UnitConstantSharpness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditUnitConstantSharpness

open WeirdAbundance WeirdAbundance.DyadicFamily

theorem family_exceeds_smaller_coefficient_statement_guard (a b : ℤ) (hb : 0 < b) (hab : a < b) :
    ∃ m : ℕ, 5 ≤ m ∧
      a * core ((2 : ℤ) ^ m) ^ 5 < b * excess ((2 : ℤ) ^ m) ^ 3 :=
  UnitSharpness.family_exceeds_smaller_coefficient a b hb hab

theorem family_coefficient_lower_bound_statement_guard (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ m : ℕ, 5 ≤ m →
      b * excess ((2 : ℤ) ^ m) ^ 3 ≤ a * core ((2 : ℤ) ^ m) ^ 5) : b ≤ a :=
  UnitSharpness.family_coefficient_lower_bound a b hb huniform

theorem dyadic_model_coefficient_lower_bound_statement_guard (a b : ℤ) (hb : 0 < b)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      (∃ m : ℕ, 1 ≤ m ∧ M = (2 : ℤ) ^ (3 * m) - 1) →
      b * E ^ 3 ≤ a * M ^ 5) : b ≤ a :=
  UnitSharpness.dyadic_model_coefficient_lower_bound a b hb huniform

#print axioms WeirdAbundance.UnitSharpness.linear_deficit_bound
#print axioms WeirdAbundance.UnitSharpness.cubic_deficit_bound
#print axioms WeirdAbundance.UnitSharpness.rational_margin
#print axioms WeirdAbundance.UnitSharpness.family_exceeds_smaller_coefficient
#print axioms WeirdAbundance.UnitSharpness.family_coefficient_lower_bound
#print axioms WeirdAbundance.UnitSharpness.dyadic_model_coefficient_lower_bound
#print axioms family_exceeds_smaller_coefficient_statement_guard
#print axioms family_coefficient_lower_bound_statement_guard
#print axioms dyadic_model_coefficient_lower_bound_statement_guard

end AuditUnitConstantSharpness
