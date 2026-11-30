import OddHighExponent

open Finset

#print axioms OddHighExponent.checkCertificate_sound
#print axioms OddHighExponent.no_admissible5
#print axioms OddHighExponent.no_admissible6
#print axioms OddHighExponent.no_admissible7
#print axioms OddHighExponent.no_admissible8
#print axioms OddHighExponent.no_admissible9
#print axioms OddHighExponent.no_admissible10
#print axioms OddHighExponent.cofactor_impossible
#print axioms OddHighExponent.admissible_of_high_three
#print axioms OddHighExponent.high_three_repeated_largest_impossible
#print axioms OddHighExponent.no_odd_primitive_abundant_high_three

/-- Statement guard expressed directly in divisor sums and standard Mathlib data. -/
example (n q : ℕ)
    (bound : n < 10^21) (odd : Odd n)
    (abundant : n < ∑ d ∈ n.properDivisors, d)
    (primitive : ∀ d ∈ n.properDivisors, (∑ e ∈ d.properDivisors, e) < d)
    (many : 6 ≤ n.primeFactors.card) (valuation : 18 ≤ n.factorization 3)
    (prime : Nat.Prime q) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : False := by
  exact OddHighExponent.no_odd_primitive_abundant_high_three bound odd abundant
    primitive (by omega) valuation prime largest repeated

/-- Compatibility guard with the old threshold-20 H4 slice. -/
example (b q j : ℕ) (hb : 1 < b) (hq : q.Prime)
    (largest : ∀ p ∈ b.primeFactors, p < q) (valuation : 20 ≤ b.factorization 3)
    (bound : b*q^(j+2) < 10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d ∈ (b*q^(j+2)).properDivisors, d.Deficient)
    (many : 5 < (b*q^(j+2)).primeFactors.card) : False := by
  exact OddHighExponent.high_three_repeated_largest_impossible
    OddHighExponent.cofactor_impossible b q j hb hq largest (by omega)
    bound odd abundant primitive many
