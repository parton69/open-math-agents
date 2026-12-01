import OptimalEquality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOptimalEquality

open Finset WeirdAbundance

theorem equality_statement_guard (M d p q E : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    368484741360099 * E ^ 3 = 388697347592000 * M ^ 5 ↔
      M = 819 ∧ d = 82 ∧ p = 901 ∧ q = 8119 ∧ E = 72980 :=
  OptimalEquality.equality_iff hM hd hdM hp hq hE hE0 hfree hEq

theorem arithmetic_strict_statement_guard (M d p q E : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hpne : p ≠ 901) :
    368484741360099 * E ^ 3 < 388697347592000 * M ^ 5 :=
  OptimalEquality.block_free_strict_of_smaller_factor_ne
    hM hd hdM hp hq hE hE0 hfree hEq hpne

theorem weird_strict_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q))
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    368484741360099 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
        388697347592000 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  OptimalEquality.weird_abundance_subquadratic_strict
    k p q hk hp hq hpodd hqodd hpq hw hEq

theorem weird_dichotomy_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ 368484741360099 * E ^ 3 < 388697347592000 * M ^ 5) :=
  OptimalEquality.weird_strict_dichotomy k p q hk hp hq hpodd hqodd hpq hw

#print axioms WeirdAbundance.OptimalEquality.affine_strict
#print axioms WeirdAbundance.OptimalEquality.d_endpoint_strict
#print axioms WeirdAbundance.OptimalEquality.endpoint_ratio_strict
#print axioms WeirdAbundance.OptimalEquality.transfer_equality
#print axioms WeirdAbundance.OptimalEquality.positive_equality
#print axioms WeirdAbundance.OptimalEquality.equality_iff
#print axioms WeirdAbundance.OptimalEquality.block_free_strict_of_smaller_factor_ne
#print axioms WeirdAbundance.OptimalEquality.weird_abundance_subquadratic_strict
#print axioms WeirdAbundance.OptimalEquality.weird_strict_dichotomy
#print axioms equality_statement_guard
#print axioms arithmetic_strict_statement_guard
#print axioms weird_strict_statement_guard
#print axioms weird_dichotomy_statement_guard

end AuditOptimalEquality
