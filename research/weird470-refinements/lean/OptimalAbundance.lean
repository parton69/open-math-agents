/-
The optimal uniform cubic constant in the divisor-block arithmetic model.
Prepared for Maurizio Parton (@parton69), with ChatGPT (GPT-6 Astra Pro), 2026-11-30.
The divisor-block setup is due to Iannucci; this file combines the independently
verified positive and negative signed-orbit estimates and records attainment.
Optimality is asserted for the arithmetic model, not for actual weird numbers.
Released under Apache-2.0.
-/
import OptimalPositive
import OptimalNegative
import SmallOffset

namespace WeirdAbundance.Optimal

open WeirdAbundance
set_option maxHeartbeats 4000000

/-- The best possible cubic constant for the unrestricted block-free model. -/
theorem block_free_subquadratic {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5 := by
  obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hE0 hfree hEq
  by_cases hs : 0 ≤ o.s
  · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
    exact OptimalPositive.positive_optimal M d p q E o.h o.s o.e hM hd hdM hp hq hE
      o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_lt hslo
      o.q_congr o.e_congr hE0
  · have hs' : o.s ≤ 0 := by omega
    have hslo : 2 ≤ -o.s := by simpa only [abs_of_nonpos hs'] using o.abs_lower
    have hneg : E ^ 3 < M ^ 5 := by
      apply OptimalNegative.negative_cube_lt M d p q E o.h (-o.s) o.e
        hM hd hdM hp hq hE o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt
      · nlinarith only [o.end_pos]
      · exact hslo
      · simpa only [sub_eq_add_neg] using o.q_congr
      · have heq : o.e + d * (-o.s - 1) = -(d * (o.s + 1) - o.e) := by ring
        rw [heq]
        exact dvd_neg.mpr o.e_congr
      · exact hE0
    have hscaled := mul_lt_mul_of_pos_left hneg
      (by norm_num : (0 : ℤ) < 368484741360099)
    have hconst := mul_lt_mul_of_pos_right
      (by norm_num : (368484741360099 : ℤ) < 388697347592000)
      (pow_pos (by omega : 0 < M) 5)
    exact (hscaled.trans hconst).le

/-- The elementary small-excess alternative and the optimal cubic alternative. -/
theorem block_free_dichotomy {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) :
    (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5) := by
  by_cases hEq : E < q
  · left
    refine ⟨hEq, ?_⟩
    have hx := mul_lt_mul_of_pos_left hEq (show 0 < d by omega)
    rw [hp] at hE
    nlinarith only [hx, hE]
  · exact Or.inr ⟨by omega,
      block_free_subquadratic hM hd hdM hp hq hE hE0 hfree (by omega)⟩

open Finset

/-- The optimal-model dichotomy applies to actual weird numbers of the prime form. -/
theorem weird_abundance_dichotomy (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5) := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hb := block_free_dichotomy hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree
  change (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
    ((q : ℤ) ≤ E ∧ 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5)
  simpa only [add_sub_cancel] using hb

/-- Explicit cubic estimate for actual weird numbers whose excess reaches q. -/
theorem weird_abundance_subquadratic (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    368484741360099 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 ≤
        388697347592000 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  have hb := weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw
  dsimp only at hb
  rcases hb with ⟨hlt, _⟩ | ⟨_, hbound⟩
  · exact False.elim ((not_lt_of_ge hEq) hlt)
  · exact hbound

/-- All arithmetic hypotheses hold at the tuple attaining the optimal constant.
This is not an actual weird prime tuple: 820 is not dyadic and 901 is composite. -/
theorem sharp_example :
    (3 : ℤ) ≤ 819 ∧ 2 ≤ (82 : ℤ) ∧ (82 : ℤ) < 819 ∧
    (901 : ℤ) = 819 + 82 ∧ (901 : ℤ) < 8119 ∧
    (72980 : ℤ) = 819 * (901 + 1) - 82 * 8119 ∧
    (0 : ℤ) < 72980 ∧ BlockFree 819 901 8119 72980 ∧
    (8119 : ℤ) ≤ 72980 ∧
    368484741360099 * (72980 : ℤ) ^ 3 =
      388697347592000 * (819 : ℤ) ^ 5 := by
  have hfree := General.sharp_family_block_free 9 (by norm_num)
  norm_num at hfree
  norm_num [hfree]

/-- Any uniform cubic coefficient in the same arithmetic model satisfies this
cross inequality. When b > 0, it states a / b is at least the optimal rational
coefficient above, without requiring division in the proof. -/
theorem uniform_coefficient_lower_bound (a b : ℤ)
    (huniform : ∀ M d p q E : ℤ,
      3 ≤ M → 2 ≤ d → d < M → p = M + d → p < q →
      E = M * (p + 1) - d * q → 0 < E → BlockFree M p q E → q ≤ E →
      b * E ^ 3 ≤ a * M ^ 5) :
    388697347592000 * b ≤ 368484741360099 * a := by
  have hfree := General.sharp_family_block_free 9 (by norm_num)
  norm_num at hfree
  have h := huniform 819 82 901 8119 72980 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hfree (by norm_num)
  norm_num at h
  nlinarith only [h]

end WeirdAbundance.Optimal
