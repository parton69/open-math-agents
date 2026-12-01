import OddBoundary17

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOddBoundary17

open OddHighExponent.Boundary

theorem boundary_one_statement_guard :
    let n : ℕ := 588559703517797997645
    n < 10^21 ∧ Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.factorization 3 = 17 ∧
    n.primeFactors.card = 6 ∧ n.factorization 1933 = 2 ∧
    (∀ p ∈ n.primeFactors, p ≤ 1933) ∧ n.Pseudoperfect :=
  boundary_example_one

theorem boundary_two_statement_guard :
    let n : ℕ := 746118080608592159775
    n < 10^21 ∧ Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.factorization 3 = 17 ∧
    n.primeFactors.card = 6 ∧ n.factorization 829 = 2 ∧
    (∀ p ∈ n.primeFactors, p ≤ 829) ∧ n.Pseudoperfect :=
  boundary_example_two

theorem not_weird_statement_guard :
    ¬ (588559703517797997645 : ℕ).Weird ∧
    ¬ (746118080608592159775 : ℕ).Weird :=
  ⟨not_weird_one, not_weird_two⟩

#print axioms OddHighExponent.Boundary.abundant_one
#print axioms OddHighExponent.Boundary.primitive_one
#print axioms OddHighExponent.Boundary.pseudoperfect_one
#print axioms OddHighExponent.Boundary.not_weird_one
#print axioms OddHighExponent.Boundary.boundary_example_one
#print axioms OddHighExponent.Boundary.abundant_two
#print axioms OddHighExponent.Boundary.primitive_two
#print axioms OddHighExponent.Boundary.pseudoperfect_two
#print axioms OddHighExponent.Boundary.not_weird_two
#print axioms OddHighExponent.Boundary.boundary_example_two
#print axioms boundary_one_statement_guard
#print axioms boundary_two_statement_guard
#print axioms not_weird_statement_guard

end AuditOddBoundary17
