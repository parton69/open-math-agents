/-
Final integration audit of the verified weird-number research modules.
The guards use Mathlib's actual Nat.Weird predicate and the canonical
Erdos470.PrimitiveWeird definition imported through PrimeGapImproved.
No conjecture theorem from the catalog is used.
-/
import SquareRootAbundance
import SquareRootSharpness
import UnitConstantSharpness
import PrimeCoreAbundance
import OptimalEqualityStability
import OddValuation17PrimitiveWeird
import PrimeGapImproved

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditFinalIntegration

open Finset

/-- The square-root estimate applies to actual weird numbers without a regime hypothesis. -/
theorem square_root_actual_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 2 <
        2 * ((2 ^ k * p * q : ℕ) : ℤ) - (p : ℤ) * q :=
  WeirdAbundance.SquareRoot.weird_abundance_square_lt_refined
    k p q hk hp hq hpodd hqodd hpq hw

/-- The unit cubic estimate retains both the high-excess and exponent hypotheses. -/
theorem unit_cubic_actual_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q))
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) (hthree : 3 ∣ k + 1) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 < ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  WeirdAbundance.PrimeCore.weird_exponent_multiple_three
    k p q hk hp hq hpodd hqodd hpq hw hEq hthree

/-- The optimal arithmetic constant gives a strict bound on actual prime tuples. -/
theorem optimal_cubic_actual_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q))
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    368484741360099 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
        388697347592000 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  WeirdAbundance.OptimalEquality.weird_abundance_subquadratic_strict
    k p q hk hp hq hpodd hqodd hpq hw hEq

/-- The inclusive localization scale is checked against the actual divisor sum. -/
theorem inclusive_tail_actual_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 ≤
      368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hoffset : r ≤ (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) + 1) :
    r * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
    ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) - 1 + r) :=
  WeirdAbundance.OptimalEqualityStability.weird_tail_bound
    k p q hk hp hq hpodd hqodd hpq hw r hr hscale hoffset

/-- The canonical primitive-weird predicate agrees with the deficiency form. -/
theorem canonical_primitive_weird_guard (n : ℕ) :
    Erdos470.PrimitiveWeird n ↔
      (Nat.Weird n ∧ ∀ d ∈ n.properDivisors, Nat.Deficient d) := by
  change (Nat.Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Nat.Weird d) ↔
    (Nat.Weird n ∧ ∀ d ∈ n.properDivisors, Nat.Deficient d)
  exact OddValuation17.PrimitiveWeird.primitive_weird_iff n

/-- The unbounded odd size theorem accepts the canonical primitive definition. -/
theorem canonical_odd_size_guard (n q : ℕ) (hodd : Odd n)
    (hprimitive : Erdos470.PrimitiveWeird n)
    (hmany : 5 < n.primeFactors.card) (hthree : 17 ≤ n.factorization 3)
    (hq : q.Prime) (hlargest : ∀ p ∈ n.primeFactors, p ≤ q)
    (hrepeated : 2 ≤ n.factorization q) :
    7743524375140 * 3 ^ (n.factorization 3) ≤ n := by
  change Nat.Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Nat.Weird d at hprimitive
  exact OddValuation17.PrimitiveWeird.size_lower_bound hodd hprimitive.1 hprimitive.2
    hmany hthree hq hlargest hrepeated

/-- The prime-gap consequence expands to the actual primitive-weird set. -/
theorem prime_gap_expanded_guard (c : ℝ) (hc : 0 < c) (hc6 : 6 * c ^ 2 < 1)
    (hgap : ∀ᶠ n in Filter.atTop,
      (primeGap n : ℝ) < c * √ ((Nat.nth Nat.Prime n : ℕ) : ℝ)) :
    Set.Infinite {n : ℕ | Nat.Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Nat.Weird d} := by
  change Set.Infinite Erdos470.PrimitiveWeird
  exact WeirdResearch.gap_six_square_imp_infinite c hc hc6 hgap

#print axioms square_root_actual_guard
#print axioms unit_cubic_actual_guard
#print axioms optimal_cubic_actual_guard
#print axioms inclusive_tail_actual_guard
#print axioms canonical_primitive_weird_guard
#print axioms canonical_odd_size_guard
#print axioms prime_gap_expanded_guard

-- The two sharpness results concern the arithmetic model; they are not assertions
-- of asymptotic optimality among actual prime-factor weird numbers.
#print axioms WeirdAbundance.UnitSharpness.dyadic_model_coefficient_lower_bound
#print axioms WeirdAbundance.SquareRootSharpness.dyadic_model_core_coefficient_lower_bound
#print axioms WeirdAbundance.SquareRootSharpness.dyadic_model_size_coefficient_lower_bound
#print axioms WeirdAbundance.PrimeCore.supercritical_has_near_cube_divisor
#print axioms WeirdAbundance.PrimeCore.weird_mersenne_prime_core
#print axioms WeirdAbundance.OptimalEquality.equality_iff
#print axioms WeirdAbundance.OptimalEqualityStability.weird_large_abundance_localizes
#print axioms OddValuation17.PrimitiveWeird.cofactor_lower_bound
#print axioms OddValuation17.PrimitiveWeird.eighteen_size_lower_bound
#print axioms OddValuation17.PrimitiveWeird.twenty_size_lower_bound
#print axioms WeirdResearch.melfi_endpoint
#print axioms WeirdResearch.gap_six_square_imp_infinite

end AuditFinalIntegration
