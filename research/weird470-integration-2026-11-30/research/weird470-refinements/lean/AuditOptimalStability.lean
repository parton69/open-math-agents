import OptimalStability

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AuditOptimalStability

open Finset WeirdAbundance

theorem localization_statement_guard (M d q E r : ℤ)
    (hr : 1 ≤ r) (hM : 0 < M) (hd : 0 ≤ d + 1)
    (hscale : 388697347592000 * r ^ 3 < 368484741360099 * M)
    (hlarge : M ^ 2 ≤ r * E)
    (hcases : (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5)) :
    E < q ∧ d < r :=
  OptimalStability.of_dichotomy hr hM hd hscale hlarge hcases

theorem tail_statement_guard (M d q E r : ℤ)
    (hr : 1 ≤ r) (hM : 0 < M) (hdr : r ≤ d + 1)
    (hscale : 388697347592000 * r ^ 3 < 368484741360099 * M)
    (hcases : (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5)) :
    r * E < M * (M + r) :=
  OptimalStability.tail_bound hr hM hdr hscale hcases

theorem weird_localization_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 <
      368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hlarge : ((2 : ℤ) ^ (k + 1) - 1) ^ 2 ≤ r *
      ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
        2 * ((2 ^ k * p * q : ℕ) : ℤ))) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    E < q ∧ (p : ℤ) - M < r :=
  OptimalStability.weird_large_abundance_localizes
    k p q hk hp hq hpodd hqodd hpq hw r hr hscale hlarge

theorem weird_tail_statement_guard (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : Nat.Weird (2 ^ k * p * q)) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 <
      368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hoffset : r ≤ (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) + 1) :
    r * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
    ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) - 1 + r) :=
  OptimalStability.weird_tail_bound
    k p q hk hp hq hpodd hqodd hpq hw r hr hscale hoffset

#print axioms WeirdAbundance.OptimalStability.of_dichotomy
#print axioms WeirdAbundance.OptimalStability.tail_bound
#print axioms WeirdAbundance.OptimalStability.weird_large_abundance_localizes
#print axioms WeirdAbundance.OptimalStability.weird_tail_bound
#print axioms localization_statement_guard
#print axioms tail_statement_guard
#print axioms weird_localization_statement_guard
#print axioms weird_tail_statement_guard

end AuditOptimalStability
