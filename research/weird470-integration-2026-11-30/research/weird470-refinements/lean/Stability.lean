/-
Quantitative localization of the smaller prime at quadratic abundance.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
-/
import GeneralAbundance

namespace WeirdAbundance.Stability

set_option maxHeartbeats 2000000

/-- Once M > 64 r^3, abundance at least M^2/r can occur only
in the one-block regime and with smaller-prime offset less than r. -/
theorem of_dichotomy {M d q E r : ℤ}
    (hr : 1 ≤ r) (hM : 0 < M) (hd : 0 ≤ d + 1)
    (hscale : 64 * r ^ 3 < M) (hlarge : M ^ 2 ≤ r * E)
    (hcases : (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ E ^ 3 < 64 * M ^ 5)) : E < q ∧ d < r := by
  have hr0 : 0 < r := by omega
  have hr2 : r ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hr3 : r ^ 2 ≤ r ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ r - 1 by omega) (sq_nonneg r)]
  have hroom : r ^ 2 + r ≤ M := by nlinarith only [hr, hr2, hr3, hscale]
  have hMr : r < M := by nlinarith only [hroom, hr2, hr]
  rcases hcases with ⟨hsmall, hbound⟩ | ⟨_, hcubic⟩
  · refine ⟨hsmall, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hlarge hd
    have h2 := mul_lt_mul_of_pos_left hbound hr0
    have hpre : (d + 1) * (M - r) < r * M := by
      by_contra hn
      have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hM.le
      nlinarith only [h1, h2, hm]
    by_contra hn
    have hm := mul_le_mul_of_nonneg_right
      (show r + 1 ≤ d + 1 by omega) (show 0 ≤ M - r by omega)
    nlinarith only [hpre, hm, hroom]
  · have hpow := pow_le_pow_left₀ (sq_nonneg M) hlarge 3
    have h1 := mul_lt_mul_of_pos_left hcubic (show 0 < r ^ 3 by positivity)
    have h2 := mul_lt_mul_of_pos_right hscale (show 0 < M ^ 5 by positivity)
    exfalso
    nlinarith only [hpow, h1, h2]

open Finset

/-- For a weird 2^k p q with quadratic-scale abundance, p must lie
in an explicit finite interval immediately above 2^(k+1)-1. -/
theorem weird_large_abundance_localizes (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 64 * r ^ 3 < (2 : ℤ) ^ (k + 1) - 1)
    (hlarge : ((2 : ℤ) ^ (k + 1) - 1) ^ 2 ≤ r *
      ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
        2 * ((2 ^ k * p * q : ℕ) : ℤ))) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    E < q ∧ (p : ℤ) - M < r := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hM : 0 < M := by
    have hr3 : 0 < r ^ 3 := by positivity
    dsimp [M]
    nlinarith only [hscale, hr3]
  have hp2 : p ≠ 2 := by intro hh; obtain ⟨u, hu⟩ := hpodd; omega
  have hlower := weird_small_prime_lower hp hq hp2 hw
  have hpM : M < (p : ℤ) := by
    have h := (show (2 : ℤ) ^ (k + 1) ≤ (p : ℤ) by
      exact_mod_cast hlower)
    dsimp [M]
    omega
  have hc := General.weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw
  change (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
    ((q : ℤ) ≤ E ∧ E ^ 3 < 64 * M ^ 5) at hc
  have hc' : (E < q ∧ ((p : ℤ) - M + 1) * E < M * (M + ((p : ℤ) - M) + 1)) ∨
    ((q : ℤ) ≤ E ∧ E ^ 3 < 64 * M ^ 5) := by
    simpa only [add_sub_cancel] using hc
  exact of_dichotomy hr hM (by omega) hscale hlarge hc'

/-- Any lower bound on the prime offset gives the corresponding abundance
constant once the dyadic scale is sufficiently large. -/
theorem tail_bound {M d q E r : ℤ}
    (hr : 1 ≤ r) (hM : 0 < M) (hdr : r ≤ d + 1)
    (hscale : 64 * r ^ 3 < M)
    (hcases : (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ E ^ 3 < 64 * M ^ 5)) : r * E < M * (M + r) := by
  by_contra hn
  have hlarge : M ^ 2 ≤ r * E := by
    have hMr : 0 ≤ M * r := mul_nonneg hM.le (by omega)
    nlinarith only [le_of_not_gt hn, hMr]
  have hloc := of_dichotomy hr hM (by omega) hscale hlarge hcases
  rcases hcases with ⟨_, hbound⟩ | ⟨hEq, _⟩
  · have hEM : M < E := by
      by_contra h
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ r by omega)
      nlinarith only [hm, le_of_not_gt hn, sq_pos_of_pos hM]
    have hm := mul_le_mul_of_nonneg_right hdr (show 0 ≤ E - M by omega)
    nlinarith only [hm, hbound, le_of_not_gt hn]
  · exact (not_lt_of_ge hEq) hloc.1

/-- A tail bound using an explicit lower bound on the smaller prime. -/
theorem weird_tail_bound (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) (r : ℤ) (hr : 1 ≤ r)
    (hscale : 64 * r ^ 3 < (2 : ℤ) ^ (k + 1) - 1)
    (hoffset : r ≤ (p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) + 1) :
    r * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
    ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) - 1 + r) := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hM : 0 < M := by
    have hr3 : 0 < r ^ 3 := by positivity
    dsimp [M]
    nlinarith only [hscale, hr3]
  have hc := General.weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw
  change (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
    ((q : ℤ) ≤ E ∧ E ^ 3 < 64 * M ^ 5) at hc
  have hc' : (E < q ∧ ((p : ℤ) - M + 1) * E < M * (M + ((p : ℤ) - M) + 1)) ∨
    ((q : ℤ) ≤ E ∧ E ^ 3 < 64 * M ^ 5) := by
    simpa only [add_sub_cancel] using hc
  exact tail_bound hr hM hoffset hscale hc'

end WeirdAbundance.Stability
