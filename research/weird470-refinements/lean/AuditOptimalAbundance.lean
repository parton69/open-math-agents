import OptimalAbundance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOptimalAbundance

open Finset WeirdAbundance

theorem arithmetic_statement_guard (M d p q E : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5 :=
  Optimal.block_free_subquadratic hM hd hdM hp hq hE hE0 hfree hEq

theorem weird_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q))
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    368484741360099 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 ≤
        388697347592000 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  Optimal.weird_abundance_subquadratic k p q hk hp hq hpodd hqodd hpq hw hEq

theorem dichotomy_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5) :=
  Optimal.weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw

#print axioms WeirdAbundance.Optimal.block_free_subquadratic
#print axioms WeirdAbundance.Optimal.block_free_dichotomy
#print axioms WeirdAbundance.Optimal.weird_abundance_dichotomy
#print axioms WeirdAbundance.Optimal.weird_abundance_subquadratic
#print axioms WeirdAbundance.Optimal.sharp_example
#print axioms WeirdAbundance.Optimal.uniform_coefficient_lower_bound
#print axioms arithmetic_statement_guard
#print axioms weird_statement_guard
#print axioms dichotomy_statement_guard

end AuditOptimalAbundance
