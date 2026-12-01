import SquareRootExample

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditSquareRootExample
open Finset

theorem statement_guard :
    let n : ℕ := 748317383223732898679700898642448278997389958709248
    let E : ℤ := (∑ d ∈ n.divisors, (d : ℤ)) - 2 * (n : ℤ)
    Nat.Weird n ∧ (∀ a ∈ n.properDivisors, ¬ Nat.Weird a) ∧ E = 38679427831177500409983536 ∧
      1999 * (n : ℤ) < 1000 * E ^ 2 ∧ E ^ 2 < 2 * (n : ℤ) :=
  WeirdAbundance.SquareRootExample.near_sharp_example

#print axioms WeirdAbundance.SquareRootExample.exact_sigma
#print axioms WeirdAbundance.SquareRootExample.exact_excess
#print axioms WeirdAbundance.SquareRootExample.near_sharp_example
#print axioms statement_guard

end AuditSquareRootExample
