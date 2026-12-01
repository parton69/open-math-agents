/-
A uniform constant 3/2 in the subquadratic abundance estimate.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The signed residue-orbit derivation is reused from GeneralAbundance. The
improvement retains its integer slack and proves explicit polynomial growth
inequalities, without a finite search or any prime-distribution hypothesis.
-/
import SmallOffset

namespace WeirdAbundance.Sharper

open WeirdAbundance
set_option maxHeartbeats 2000000

/-- An elementary polynomial estimate for the positive-step growth scale. -/
lemma three_halves_polynomial (h U : ℤ) (hh : 1 ≤ h) (hU : h + 2 ≤ U) :
    2 * (h + 1) ^ 3 * U ≤ 3 * (h * U + 1) ^ 2 := by
  have hv : 0 ≤ U - h - 2 := by omega
  have hh1 : 0 ≤ h - 1 := by omega
  have hh2 : 0 ≤ 2 * h - 1 := by omega
  have h1 : 0 ≤ (h + 1) ^ 3 * (h - 1) := by positivity
  have h2 : 0 ≤ 2 * (h + 1) ^ 2 * (2 * h - 1) * (U - h - 2) := by positivity
  have h3 : 0 ≤ 3 * h ^ 2 * (U - h - 2) ^ 2 := by positivity
  nlinarith only [h1, h2, h3]

/-- Transfer the elementary product scale to the strict cubic bound. -/
lemma three_halves_finish (M E h t U : ℤ)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hh : 1 ≤ h) (ht : 1 ≤ t)
    (hU : h + 2 ≤ U) (htU : t + 1 ≤ U)
    (hscale : (t + 1) * (h * U + 1) ≤ M)
    (hbound : E < (h + 1) * (t + 1) * M) :
    2 * E ^ 3 < 3 * M ^ 5 := by
  have hU0 : 0 ≤ U := by omega
  have hpoly := three_halves_polynomial h U hh hU
  have htmul := mul_le_mul_of_nonneg_left htU
    (show 0 ≤ 2 * (h + 1) ^ 3 by positivity)
  have hbase : 2 * (h + 1) ^ 3 * (t + 1) ≤ 3 * (h * U + 1) ^ 2 :=
    htmul.trans hpoly
  have hmul := mul_le_mul_of_nonneg_right hbase (sq_nonneg (t + 1))
  have hsquare := pow_le_pow_left₀
    (show 0 ≤ (t + 1) * (h * U + 1) by positivity) hscale 2
  have hcoef : 2 * ((h + 1) * (t + 1)) ^ 3 ≤ 3 * M ^ 2 := by
    nlinarith only [hmul, hsquare]
  have hcube := pow_lt_pow_left₀ hbound hE (by decide : (3 : ℕ) ≠ 0)
  have hlast := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ M ^ 3 by positivity)
  nlinarith only [hcube, hlast]

/-- Integer slack supplies a stronger scale in the exceptional negative case. -/
lemma negative_square (H : ℤ) (hH : 2 ≤ H) :
    32 * H ^ 3 < (2 * H ^ 2 + 3 * H + 3) ^ 2 := by
  by_cases hh : H = 2
  · subst H; norm_num
  · have hH3 : 3 ≤ H := by omega
    have hv : 0 ≤ H - 3 := by omega
    have hp : 0 < 4 * (H - 3) ^ 4 + 28 * (H - 3) ^ 3 +
        57 * (H - 3) ^ 2 + 36 * (H - 3) + 36 := by positivity
    nlinarith only [hp]

lemma exceptional_negative_finish (M E H : ℤ)
    (hM : 3 ≤ M) (hE : 0 ≤ E) (hH : 2 ≤ H)
    (hscale : 2 * H ^ 2 + 3 * H + 3 ≤ M)
    (hbound : 3 * E < 10 * H * M) : 2 * E ^ 3 < 3 * M ^ 5 := by
  have hbase := negative_square H hH
  have hsq := pow_le_pow_left₀
    (show 0 ≤ 2 * H ^ 2 + 3 * H + 3 by positivity) hscale 2
  have hs : 32 * H ^ 3 < M ^ 2 := hbase.trans_le hsq
  have hm := mul_lt_mul_of_pos_right hs (show 0 < M ^ 3 by positivity)
  have hc := pow_lt_pow_left₀ hbound
    (show 0 ≤ 3 * E by positivity) (by decide : (3 : ℕ) ≠ 0)
  have hx : 0 ≤ H ^ 3 * M ^ 3 := by positivity
  nlinarith only [hm, hc, hx]

theorem positive_three_halves
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M)
    (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d)
    (hend : e + h * s < d)
    (hslo : 2 ≤ s)
    (hqmod : p ∣ q - s) (hemod : p ∣ d * (s + 1) - e)
    (hE0 : 0 < E) : 2 * E ^ 3 < 3 * M ^ 5 := by
  have hp0 : 0 < p := by omega
  have hd0 : 0 < d := by omega
  have hs0 : 0 < s := by omega
  have hhs : s ≤ h * s := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ h - 1) (le_of_lt hs0)]
  have hsd : s < d := by omega
  rcases hqmod with ⟨t, htdef⟩
  have hqeq : q = t * p + s := by nlinarith only [htdef]
  have ht : 1 ≤ t := by
    by_contra hn
    have htp : t * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith only [hqp, hqeq, htp, hsd, hp, hM]
  rcases hemod with ⟨l, hldef⟩
  have heq : d * (s + 1) = l * p + e := by nlinarith only [hldef]
  have hl : 1 ≤ l := by
    by_contra hn
    have hlp : l * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith only [heq, hlp, hed, mul_nonneg (le_of_lt hd0) (le_of_lt hs0)]
  have hEeq : E = (M + 1 - d * t - l) * p - e := by
    rw [hqeq] at hE
    nlinarith only [hE, heq, hp]
  let j : ℤ := M + 1 - d * t - l - h * t
  have hreq : E - h * q = j * p - (e + h * s) := by
    dsimp [j]
    rw [hqeq, hEeq]
    ring
  have hj : 1 ≤ j := by
    by_contra hn
    have hjp : j * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have hhs0 : 0 ≤ h * s := by positivity
    nlinarith only [hjp, hreq, hrem0, he0, hhs0]
  have hjt : j ≤ t := by
    by_contra hn
    have hx : (t + 1) * p ≤ j * p := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith only [hx, hreq, hqeq, hp, hend, hremq, hsd, hdM]
  let r : ℤ := j - 1
  have hr : 0 ≤ r := by dsimp [r]; omega
  have hrt : r < t := by dsimp [r]; omega
  have hMeq : M = t * (d + h) + l + r := by dsimp [r, j]; ring
  let a : ℤ := s - l * (t + 1)
  have heeq : e = d * (a + 1) - l * (t * h + l + r) := by
    rw [hp, hMeq] at heq
    dsimp [a]
    nlinarith only [heq]
  have hprod : 0 < l * (t * h + l + r) := by positivity
  have ha : 0 ≤ a := by
    by_contra hn
    have hda : d * (a + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    nlinarith only [hda, heeq, hprod, he0]
  have hld : l * (t + 1) ≤ s := by dsimp [a] at ha; omega
  have hineq : d * a + h * (l + a) < l * (l + r) := by
    dsimp [a] at heeq ⊢
    nlinarith only [heeq, hend]
  have hhl : h < l + r := by
    by_contra hn
    have hmul : l * (l + r) ≤ l * h := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith only [hmul, hineq, mul_nonneg (by omega : 0 ≤ d) ha,
      mul_nonneg (by omega : 0 ≤ h) ha]
  have hhsd : h * s < d := by omega
  have hhsld := mul_le_mul_of_nonneg_left hld (show 0 ≤ h by omega)
  have hds : h * l * (t + 1) + 1 ≤ d := by
    have hx : h * l * (t + 1) < d := by nlinarith only [hhsd, hhsld]
    omega
  have hroom : h + 1 ≤ l + r := by omega
  have hdmul := mul_le_mul_of_nonneg_left hds (show 0 ≤ t by omega)
  have hscale : (t + 1) * (h * (l * t + 1) + 1) ≤ M := by
    nlinarith only [hdmul, hMeq, hroom]
  have hlt : l + t ≤ l * t + 1 := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t - 1)]
  have hU : h + 2 ≤ l * t + 1 := by omega
  have htU : t + 1 ≤ l * t + 1 := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t)]
  have hEc : E = (h * t + r + 1) * p - e := by
    rw [hEeq]
    nlinarith only [hMeq]
  have h1 : E < t * (h + 1) * p := by
    have hm := mul_le_mul_of_nonneg_right (show r + 1 ≤ t by omega) hp0.le
    nlinarith only [hm, hEc, he0]
  have htd : t * d < M := by
    have hhpos : 0 < t * h := by positivity
    nlinarith only [hMeq, hhpos, hl, hr]
  have htmul := mul_lt_mul_of_pos_left htd (show 0 < h + 1 by omega)
  have hbound : E < (h + 1) * (t + 1) * M := by
    rw [hp] at h1
    nlinarith only [h1, htmul]
  exact three_halves_finish M E h t (l * t + 1) (by omega) hE0.le
    hh ht hU htU hscale hbound

theorem negative_three_halves
    (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1))
    (hE0 : 0 < E) : 2 * E ^ 3 < 3 * M ^ 5 := by
  have hp0 : 0 < p := by omega
  have hd0 : 0 < d := by omega
  have hu0 : 0 < u := by omega
  have hhu : u ≤ h * u := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ h - 1) (le_of_lt hu0)]
  have hud : u < d := by omega
  rcases hqmod with ⟨t, htdef⟩
  have hqeq : q = t * p - u := by nlinarith only [htdef]
  have ht : 2 ≤ t := by
    by_contra hn
    have htp : t * p ≤ p := by
      have := mul_le_mul_of_nonneg_right (by omega : t ≤ 1) (by omega : 0 ≤ p)
      simpa using this
    nlinarith only [hqp, hqeq, htp, hu0]
  rcases hemod with ⟨l, hldef⟩
  have heq : e = l * p - d * (u - 1) := by nlinarith only [hldef]
  have hl : 1 ≤ l := by
    by_contra hn
    have hlp : l * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith only [heq, hlp, he0,
      mul_nonneg (by omega : 0 ≤ d) (by omega : 0 ≤ u - 1)]
  have hll : 2 * l < u := by
    have hlp : l * p < d * u := by nlinarith only [heq, hed]
    have htwo : 2 * d < p := by omega
    by_contra hn
    have hmul : d * u ≤ d * (2 * l) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hmul' : 2 * d * l < p * l := mul_lt_mul_of_pos_right htwo (by omega)
    nlinarith only [hmul, hmul', hlp]
  have hEeq : E = (M - d * t + 1 + l) * p - e := by
    rw [hqeq] at hE
    nlinarith only [hE, heq, hp]
  let j : ℤ := M - d * t + 1 + l - h * t
  have hreq : E - h * q = j * p - (e - h * u) := by
    dsimp [j]
    rw [hqeq, hEeq]
    ring
  have hj : 1 ≤ j := by
    by_contra hn
    have hjp : j * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith only [hjp, hreq, hrem0, hend0]
  have hjt : j ≤ t := by
    by_contra hn
    have hx : (t + 1) * p ≤ j * p := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith only [hx, hreq, hqeq, hremq, hed, hud, hp, hM, hu0,
      mul_nonneg (by omega : 0 ≤ h) (by omega : 0 ≤ u)]
  let v : ℤ := j - 1
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hvt : v < t := by dsimp [v]; omega
  have hMeq : M = t * (d + h) - l + v := by dsimp [v, j]; ring
  let a : ℤ := u - l * (t + 1)
  have heeq : e = d * (1 - a) + l * (t * h - l + v) := by
    rw [hp, hMeq] at heq
    dsimp [a]
    nlinarith only [heq]
  have hEc : E = (h * t + v + 1) * p - e := by
    rw [hEeq]
    nlinarith only [hMeq]
  have h1 : E < t * (h + 1) * p := by
    have hm := mul_le_mul_of_nonneg_right (show v + 1 ≤ t by omega) hp0.le
    nlinarith only [hm, hEc, he0]
  by_cases ha : a ≤ 0
  · have hinner : t * h < l := by
      by_contra hn
      have hx : 0 ≤ t * h - l + v := by omega
      have hprod := mul_nonneg (show 0 ≤ l by omega) hx
      have hda := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ -a by omega)
      nlinarith only [heeq, hed, hprod, hda]
    let H : ℤ := h * t
    have hH : 2 ≤ H := by
      have hx := mul_le_mul_of_nonneg_right hh (show 0 ≤ t by omega)
      dsimp [H]
      nlinarith only [hx, ht]
    have hlH : H + 1 ≤ l := by dsimp [H]; nlinarith only [hinner]
    have hul : 2 * l + 1 ≤ u := by omega
    have hhul := mul_le_mul_of_nonneg_left hul (show 0 ≤ h by omega)
    have hdstrong : 2 * h * l + h + 2 ≤ d := by
      nlinarith only [hhul, hed, hend0]
    have hdmul := mul_le_mul_of_nonneg_left hdstrong (show 0 ≤ t by omega)
    have hpre : (2 * H - 1) * l + 2 * H + 2 * t ≤ M := by
      dsimp [H]
      nlinarith only [hdmul, hMeq, hv]
    have hlmul := mul_le_mul_of_nonneg_left hlH (show 0 ≤ 2 * H - 1 by omega)
    have hscale : 2 * H ^ 2 + 3 * H + 3 ≤ M := by
      nlinarith only [hpre, hlmul, ht]
    have hld : 2 * l < d := by omega
    have htd : 2 * d ≤ t * d :=
      mul_le_mul_of_nonneg_right ht (show 0 ≤ d by omega)
    have hth : 0 ≤ t * h := by positivity
    have hdM' : 3 * d < 2 * M := by
      nlinarith only [hMeq, htd, hld, hv, hth]
    have hpM' : 3 * p < 5 * M := by nlinarith only [hp, hdM']
    have h2 := mul_le_mul_of_nonneg_right (show h + 1 ≤ 2 * h by omega)
      (show 0 ≤ t * p by positivity)
    have h3 := mul_lt_mul_of_pos_right hpM' (show 0 < 2 * h * t by positivity)
    have hbound : 3 * E < 10 * H * M := by
      dsimp [H]
      nlinarith only [h1, h2, h3]
    exact exceptional_negative_finish M E H hM hE0.le hH hscale hbound
  · have ha1 : 1 ≤ a := by omega
    have hfinal : e - h * u = d * (1 - a) - h * (l + a) + l * (v - l) := by
      dsimp [a] at heeq ⊢
      nlinarith only [heeq]
    have hhl : h < v - l := by
      have hx : d * (1 - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have hy := mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ a by omega)
      by_contra hn
      have hz := mul_le_mul_of_nonneg_left (show v - l ≤ h by omega)
        (show 0 ≤ l by omega)
      nlinarith only [hfinal, hx, hy, hz, hend0]
    have htd : t * d < M := by
      have hx : 0 ≤ t * h := by positivity
      nlinarith only [hMeq, hhl, hx, hh]
    have hut : t + 2 ≤ u := by
      have hx := mul_le_mul_of_nonneg_right hl (show 0 ≤ t + 1 by omega)
      dsimp [a] at ha1
      nlinarith only [hx, ha1]
    have hhu := mul_le_mul_of_nonneg_left hut (show 0 ≤ h by omega)
    have hdstrong : h * (t + 2) + 1 ≤ d := by
      nlinarith only [hhu, hend0, hed]
    have hdmul := mul_le_mul_of_nonneg_left hdstrong (show 0 ≤ t by omega)
    have hvr : h + 1 ≤ v - l := by omega
    have hht0 : 0 ≤ h * t := by positivity
    have hscale : (t + 1) * (h * (t + 1) + 1) ≤ M := by
      nlinarith only [hdmul, hMeq, hvr, hht0]
    have hU : h + 2 ≤ t + 1 := by omega
    have htmul := mul_lt_mul_of_pos_left htd (show 0 < h + 1 by omega)
    have hbound : E < (h + 1) * (t + 1) * M := by
      rw [hp] at h1
      nlinarith only [h1, htmul]
    exact three_halves_finish M E h t (t + 1) (by omega) hE0.le
      hh (by omega) hU (le_refl _) hscale hbound

/-- The uniform subquadratic estimate with constant 3/2. No primality,
parity or power-of-two condition is needed for this arithmetic theorem. -/
theorem block_free_subquadratic {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    2 * E ^ 3 < 3 * M ^ 5 := by
  obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hE0 hfree hEq
  by_cases hs : 0 ≤ o.s
  · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
    exact positive_three_halves M d p q E o.h o.s o.e hM hd hdM hp hq hE
      o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_lt hslo
      o.q_congr o.e_congr hE0
  · have hs' : o.s ≤ 0 := by omega
    have hslo : 2 ≤ -o.s := by simpa only [abs_of_nonpos hs'] using o.abs_lower
    apply negative_three_halves M d p q E o.h (-o.s) o.e hM hd hdM hp hq hE
      o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt
    · nlinarith only [o.end_pos]
    · exact hslo
    · simpa only [sub_eq_add_neg] using o.q_congr
    · have heq : o.e + d * (-o.s - 1) = -(d * (o.s + 1) - o.e) := by ring
      rw [heq]
      exact dvd_neg.mpr o.e_congr
    · exact hE0

/-- The abundance dichotomy with the sharpened uniform constant. -/
theorem block_free_dichotomy {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) :
    (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ 2 * E ^ 3 < 3 * M ^ 5) := by
  by_cases hEq : E < q
  · left
    refine ⟨hEq, ?_⟩
    have hx := mul_lt_mul_of_pos_left hEq (show 0 < d by omega)
    rw [hp] at hE
    nlinarith only [hx, hE]
  · exact Or.inr ⟨by omega,
      block_free_subquadratic hM hd hdM hp hq hE hE0 hfree (by omega)⟩

open Finset

/-- The sharpened dichotomy for actual Mathlib weird numbers. -/
theorem weird_abundance_dichotomy (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ 2 * E ^ 3 < 3 * M ^ 5) := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hb := block_free_dichotomy hM hd hdM (by ring : (p : ℤ) = M + ((p : ℤ) - M))
    hq hE hE0 hfree
  change (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
    ((q : ℤ) ≤ E ∧ 2 * E ^ 3 < 3 * M ^ 5)
  simpa only [add_sub_cancel] using hb

/-- If the excess of a weird 2^k p q reaches q, its cubic bound has
uniform constant 3/2 rather than the preliminary constant 64. -/
theorem weird_abundance_subquadratic (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    2 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
        3 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  have hb := weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw
  dsimp only at hb
  rcases hb with ⟨hlt, _⟩ | ⟨_, hbound⟩
  · exact False.elim ((not_lt_of_ge hEq) hlt)
  · exact hbound

end WeirdAbundance.Sharper
