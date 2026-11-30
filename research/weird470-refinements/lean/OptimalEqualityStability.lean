/-
Inclusive optimal-scale localization for actual weird prime tuples.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
The scale equality is impossible by parity: its left side is even and right
side is odd. The earlier arithmetic strict-scale module is preserved.
-/
import OptimalEquality
import OptimalStability

namespace WeirdAbundance.OptimalEqualityStability

open Finset

/-- An odd M prevents equality at the optimal rational scale. -/
lemma scale_strict_of_odd (M r : ℤ) (hodd : Odd M)
    (hscale : 388697347592000 * r ^ 3 ≤ 368484741360099 * M) :
    388697347592000 * r ^ 3 < 368484741360099 * M := by
  have heven : Even (388697347592000 * r ^ 3) :=
    (show Even (388697347592000 : ℤ) from ⟨194348673796000, by norm_num⟩).mul_right _
  have hright : Odd (368484741360099 * M) :=
    (show Odd (368484741360099 : ℤ) from ⟨184242370680049, by norm_num⟩).mul hodd
  apply lt_of_le_of_ne hscale
  intro heq
  exact (Int.not_even_iff_odd.mpr hright) (heq ▸ heven)

/-- The actual-prime localization theorem at the inclusive optimal scale. -/
theorem weird_large_abundance_localizes (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 ≤ 368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hlarge : ((2 : ℤ) ^ (k + 1) - 1) ^ 2 ≤ r *
      ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
        2 * ((2 ^ k * p * q : ℕ) : ℤ))) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    E < q ∧ (p : ℤ) - M < r := by
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  have hodd : Odd ((2 : ℤ) ^ (k + 1) - 1) := hdata.2.1
  exact OptimalStability.weird_large_abundance_localizes k p q hk hp hq hpodd hqodd hpq hw r hr
    (scale_strict_of_odd _ r hodd hscale) hlarge

/-- The actual-prime offset tail theorem at the inclusive optimal scale. -/
theorem weird_tail_bound (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 388697347592000 * r ^ 3 ≤ 368484741360099 * ((2 : ℤ) ^ (k + 1) - 1))
    (hoffset : r ≤ (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) + 1) :
    r * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
    ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) - 1 + r) := by
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  have hodd : Odd ((2 : ℤ) ^ (k + 1) - 1) := hdata.2.1
  exact OptimalStability.weird_tail_bound k p q hk hp hq hpodd hqodd hpq hw r hr
    (scale_strict_of_odd _ r hodd hscale) hoffset

end WeirdAbundance.OptimalEqualityStability
