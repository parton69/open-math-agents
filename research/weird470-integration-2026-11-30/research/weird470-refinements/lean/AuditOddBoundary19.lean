import OddBoundary19

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOddBoundary19

open OddHighExponent.Boundary19

theorem boundary_three_statement_guard :
    let n : ℕ := 8777178125762635070955
    n < 10^22 ∧ Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.factorization 3 = 19 ∧
    n.primeFactors.card = 6 ∧ n.factorization 1871 = 2 ∧
    (∀ p ∈ n.primeFactors, p ≤ 1871) ∧ n.Pseudoperfect :=
  boundary_example_three

theorem primitive_statement_guard :
    ∀ d ∈ (8777178125762635070955 : ℕ).properDivisors, d.Deficient := primitive_three

theorem pseudoperfect_statement_guard : (8777178125762635070955 : ℕ).Pseudoperfect := pseudoperfect_three

theorem not_weird_statement_guard : ¬ (8777178125762635070955 : ℕ).Weird := not_weird_three

theorem range_statement_guard :
    (10^21 : ℕ) < 8777178125762635070955 ∧ (8777178125762635070955 : ℕ) < 9*10^21 := range_three

#print axioms OddHighExponent.Boundary19.abundant_three
#print axioms OddHighExponent.Boundary19.primitive_three
#print axioms OddHighExponent.Boundary19.pseudoperfect_three
#print axioms OddHighExponent.Boundary19.not_weird_three
#print axioms OddHighExponent.Boundary19.range_three
#print axioms OddHighExponent.Boundary19.boundary_example_three
#print axioms boundary_three_statement_guard
#print axioms primitive_statement_guard
#print axioms pseudoperfect_statement_guard
#print axioms not_weird_statement_guard
#print axioms range_statement_guard

end AuditOddBoundary19
