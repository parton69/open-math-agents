import OddCofactorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Finset

namespace AuditOddCofactorBound

theorem size_statement_guard (n q : ℕ) (odd : Odd n)
    (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 18 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    2581174791714 * 3 ^ n.factorization 3 ≤ n :=
  OddHighExponent.SizeBound.cofactor_lower_bound odd abundant primitive (by omega)
    valuation prime largest repeated

theorem extended_range_statement_guard (n q : ℕ) (bound : n < 9 * 10 ^ 21)
    (odd : Odd n) (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 20 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : False :=
  OddHighExponent.SizeBound.no_below_nine_times_10_pow21 bound odd abundant
    primitive (by omega) valuation prime largest repeated

#print axioms OddHighExponent.SizeBound.admissible_of_cofactor_bound
#print axioms OddHighExponent.SizeBound.cofactor_lower_bound
#print axioms OddHighExponent.SizeBound.no_below_scaled_bound
#print axioms OddHighExponent.SizeBound.no_below_nine_times_10_pow21
#print axioms size_statement_guard
#print axioms extended_range_statement_guard

end AuditOddCofactorBound
