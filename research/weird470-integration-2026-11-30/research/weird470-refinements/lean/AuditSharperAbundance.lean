import SharperAbundance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditSharperAbundance

open Finset WeirdAbundance

theorem arithmetic_statement_guard (M d p q E : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    2 * E ^ 3 < 3 * M ^ 5 :=
  Sharper.block_free_subquadratic hM hd hdM hp hq hE hE0 hfree hEq

theorem weird_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q))
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    2 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
        3 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 :=
  Sharper.weird_abundance_subquadratic k p q hk hp hq hpodd hqodd hpq hw hEq

theorem dichotomy_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ 2 * E ^ 3 < 3 * M ^ 5) :=
  Sharper.weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw

#print axioms WeirdAbundance.Sharper.three_halves_polynomial
#print axioms WeirdAbundance.Sharper.three_halves_finish
#print axioms WeirdAbundance.Sharper.negative_square
#print axioms WeirdAbundance.Sharper.exceptional_negative_finish
#print axioms WeirdAbundance.Sharper.positive_three_halves
#print axioms WeirdAbundance.Sharper.negative_three_halves
#print axioms WeirdAbundance.Sharper.block_free_subquadratic
#print axioms WeirdAbundance.Sharper.block_free_dichotomy
#print axioms WeirdAbundance.Sharper.weird_abundance_dichotomy
#print axioms WeirdAbundance.Sharper.weird_abundance_subquadratic
#print axioms arithmetic_statement_guard
#print axioms weird_statement_guard
#print axioms dichotomy_statement_guard

end AuditSharperAbundance
