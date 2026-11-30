import SquareRootAbundance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditSquareRootAbundance
open Finset WeirdAbundance

theorem arithmetic_statement_guard (M d p q E : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) : E ^ 2 < M * p * q :=
  SquareRoot.block_free_square_lt hM hd hdM hp hq hE hE0 hfree

theorem refined_weird_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 2 <
        2 * ((2 ^ k * p * q : ℕ) : ℤ) - (p : ℤ) * q :=
  SquareRoot.weird_abundance_square_lt_refined k p q hk hp hq hpodd hqodd hpq hw

theorem weird_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 2 <
        2 * ((2 ^ k * p * q : ℕ) : ℤ) :=
  SquareRoot.weird_abundance_square_lt k p q hk hp hq hpodd hqodd hpq hw

#print axioms WeirdAbundance.SquareRoot.positive_square_lt
#print axioms WeirdAbundance.SquareRoot.negative_square_lt
#print axioms WeirdAbundance.SquareRoot.block_free_square_lt
#print axioms WeirdAbundance.SquareRoot.weird_abundance_square_lt_core
#print axioms WeirdAbundance.SquareRoot.weird_abundance_square_lt_refined
#print axioms WeirdAbundance.SquareRoot.weird_abundance_square_lt
#print axioms arithmetic_statement_guard
#print axioms refined_weird_statement_guard
#print axioms weird_statement_guard

end AuditSquareRootAbundance
