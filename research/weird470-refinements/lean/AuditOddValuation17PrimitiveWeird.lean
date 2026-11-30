import OddValuation17PrimitiveWeird

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOddValuation17PrimitiveWeird
open Finset

/-- Direct Mathlib statement with divisor-minimal weirdness as its sole primitivity hypothesis. -/
theorem size_statement_guard (n q : ℕ)
    (odd : Odd n) (weird : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, ¬ d.Weird)
    (many : 6 ≤ n.primeFactors.card) (valuation : 17 ≤ n.factorization 3)
    (prime : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 7743524375140 * 3^(n.factorization 3) ≤ n :=
  OddValuation17.PrimitiveWeird.size_lower_bound odd weird primitive
    (by omega) valuation prime largest repeated

/-- The generic primitive-weird equivalence is independent of any finite classifier. -/
theorem primitive_statement_guard (n : ℕ) :
    (n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird) ↔
      (n.Weird ∧ ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d) :=
  OddValuation17.PrimitiveWeird.primitive_weird_iff n

#print axioms OddValuation17.PrimitiveWeird.pseudoperfect_of_dvd
#print axioms OddValuation17.PrimitiveWeird.all_proper_divisors_deficient
#print axioms OddValuation17.PrimitiveWeird.primitive_weird_iff
#print axioms OddValuation17.PrimitiveWeird.cofactor_lower_bound
#print axioms OddValuation17.PrimitiveWeird.size_lower_bound
#print axioms OddValuation17.PrimitiveWeird.eighteen_size_lower_bound
#print axioms OddValuation17.PrimitiveWeird.twenty_size_lower_bound
#print axioms size_statement_guard
#print axioms primitive_statement_guard

end AuditOddValuation17PrimitiveWeird
