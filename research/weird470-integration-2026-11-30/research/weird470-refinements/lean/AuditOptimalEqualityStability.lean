import OptimalEqualityStability

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOptimalEqualityStability

open Finset WeirdAbundance

theorem scale_statement_guard (M r : ℤ) (hodd : Odd M)
    (hscale : 388697347592000 * r ^ 3 ≤ 368484741360099 * M) :
    388697347592000 * r ^ 3 < 368484741360099 * M :=
  OptimalEqualityStability.scale_strict_of_odd M r hodd hscale

theorem weird_large_abundance_localizes_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 ≤ 368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hlarge : ((2 : ℤ) ^ (k + 1) - 1) ^ 2 ≤ r *
      ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
        2 * ((2 ^ k * p * q : ℕ) : ℤ))) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    E < q ∧ (p : ℤ) - M < r :=
  OptimalEqualityStability.weird_large_abundance_localizes k p q hk hp hq hpodd hqodd hpq hw r hr
    hscale hlarge

theorem weird_tail_bound_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 ≤ 368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hoffset : r ≤ (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) + 1) :
    r * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
    ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) - 1 + r) :=
  OptimalEqualityStability.weird_tail_bound k p q hk hp hq hpodd hqodd hpq hw r hr
    hscale hoffset

#print axioms WeirdAbundance.OptimalEqualityStability.scale_strict_of_odd
#print axioms WeirdAbundance.OptimalEqualityStability.weird_large_abundance_localizes
#print axioms WeirdAbundance.OptimalEqualityStability.weird_tail_bound
#print axioms scale_statement_guard
#print axioms weird_large_abundance_localizes_statement_guard
#print axioms weird_tail_bound_statement_guard

end AuditOptimalEqualityStability
