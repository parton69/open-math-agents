import OddValuation17Unbounded

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace AuditOddValuation17

/-- Exact two-value statement, expressed using ordinary divisor sums. -/
theorem below_cutoff_statement_guard (n q : ℕ)
    (bound : n < 10^21) (odd : Odd n)
    (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 17 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    n = 588559703517797997645 ∨ n = 746118080608592159775 :=
  OddValuation17.primitive_abundant_classification bound odd abundant primitive
    (by omega) valuation prime largest repeated

/-- No absolute bound on n and no classifier hypothesis occurs in this theorem. -/
theorem unbounded_classification_statement_guard (n q : ℕ)
    (odd : Odd n) (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 17 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q)
    (cofactor : n / 3^(n.factorization 3) < 7743524375140) :
    n = 588559703517797997645 ∨ n = 746118080608592159775 ∨
      n = 8777178125762635070955 :=
  OddValuation17.Unbounded.primitive_abundant_classification odd abundant primitive
    (by omega) valuation prime largest repeated cofactor

/-- The sharp cofactor bound retains all structural assumptions explicitly. -/
theorem sharp_bound_statement_guard (n q : ℕ)
    (odd : Odd n) (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 18 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7551810306865 ≤ n / 3^(n.factorization 3) :=
  OddValuation17.Unbounded.primitive_abundant_cofactor_lower_bound odd abundant primitive
    (by omega) valuation prime largest repeated

/-- The equality case is unique within the stated structural class. -/
theorem equality_statement_guard (n q : ℕ)
    (odd : Odd n) (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 18 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    n / 3^(n.factorization 3) = 7551810306865 ↔ n = 8777178125762635070955 :=
  OddValuation17.Unbounded.cofactor_lower_bound_eq_iff odd abundant primitive
    (by omega) valuation prime largest repeated

/-- Weirdness does not replace the primitive-abundant hypothesis. -/
theorem weird_size_statement_guard (n q : ℕ)
    (odd : Odd n) (weird : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 17 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 7743524375140 * 3^(n.factorization 3) ≤ n :=
  OddValuation17.Unbounded.weird_size_lower_bound odd weird primitive
    (by omega) valuation prime largest repeated

/-- The valuation-18 numeric consequence holds already for the PAN structural class. -/
theorem eighteen_statement_guard (n q : ℕ)
    (odd : Odd n) (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 18 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 3000000000000158243460 ≤ n :=
  OddValuation17.Unbounded.primitive_abundant_eighteen_size_lower_bound odd abundant primitive
    (by omega) valuation prime largest repeated

/-- The valuation-20 numeric consequence holds already for the PAN structural class. -/
theorem twenty_statement_guard (n q : ℕ)
    (odd : Odd n) (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 20 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 27000000000001424191140 ≤ n :=
  OddValuation17.Unbounded.primitive_abundant_twenty_size_lower_bound odd abundant primitive
    (by omega) valuation prime largest repeated

#print axioms OddValuation17.checkCertificate_sound
#print axioms OddValuation17.no_admissible5
#print axioms OddValuation17.no_admissible6
#print axioms OddValuation17.no_admissible7
#print axioms OddValuation17.no_admissible8
#print axioms OddValuation17.no_admissible9
#print axioms OddValuation17.no_admissible10
#print axioms OddValuation17.cofactor_classification
#print axioms OddValuation17.primitive_abundant_classification
#print axioms OddValuation17.primitive_abundant_pseudoperfect
#print axioms OddValuation17.no_odd_primitive_weird_high_three
#print axioms OddValuation17.high_three_slice_iff
#print axioms OddValuation17.Unbounded.primitive_abundant_same_cofactor
#print axioms OddValuation17.Unbounded.primitive_abundant_classification
#print axioms OddValuation17.Unbounded.primitive_abundant_pseudoperfect
#print axioms OddValuation17.Unbounded.primitive_abundant_seven_primes_cofactor_lower_bound
#print axioms OddValuation17.Unbounded.primitive_abundant_cofactor_lower_bound
#print axioms OddValuation17.Unbounded.cofactor_lower_bound_eq_iff
#print axioms OddValuation17.Unbounded.primitive_abundant_cofactor_cap
#print axioms OddValuation17.Unbounded.primitive_abundant_size_lower_bound
#print axioms OddValuation17.Unbounded.primitive_abundant_size_cap
#print axioms OddValuation17.Unbounded.primitive_abundant_eighteen_size_lower_bound
#print axioms OddValuation17.Unbounded.primitive_abundant_twenty_size_lower_bound
#print axioms OddValuation17.Unbounded.weird_cofactor_lower_bound
#print axioms OddValuation17.Unbounded.weird_size_lower_bound
#print axioms OddValuation17.Unbounded.weird_twenty_size_lower_bound
#print axioms OddValuation17.Unbounded.small_cofactor_slice_iff
#print axioms OddValuation17.Unbounded.sharp_cofactor_bound_attained
#print axioms below_cutoff_statement_guard
#print axioms unbounded_classification_statement_guard
#print axioms sharp_bound_statement_guard
#print axioms equality_statement_guard
#print axioms weird_size_statement_guard
#print axioms eighteen_statement_guard
#print axioms twenty_statement_guard

end AuditOddValuation17
