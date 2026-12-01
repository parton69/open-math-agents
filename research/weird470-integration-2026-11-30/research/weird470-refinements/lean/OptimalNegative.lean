/-
The negative signed-orbit case has cubic constant one.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The orbit derivation is reused, with attribution, from GeneralAbundance and
SharperAbundance. The new argument retains integer slack and splits the
negative auxiliary parameter into nonpositive and positive cases. No primality,
parity, or dyadic assumption is used.
-/
import SharperAbundance

namespace WeirdAbundance.OptimalNegative

open WeirdAbundance
set_option maxHeartbeats 2000000

private lemma positive_a_polynomial (h t : ℤ) (hh : 1 ≤ h) (ht : h + 4 ≤ t) :
    (h + 1) ^ 3 * (t + 1) < (h * (t + 1) + 1) ^ 2 := by
  have hw : 0 ≤ h - 1 := by omega
  have hz : 0 ≤ t - h - 4 := by omega
  have hp : 0 < (h - 1) ^ 3 * (t - h - 4) + 2 * (h - 1) ^ 3 +
      (h - 1) ^ 2 * (t - h - 4) ^ 2 +
      10 * (h - 1) ^ 2 * (t - h - 4) + 15 * (h - 1) ^ 2 +
      2 * (h - 1) * (t - h - 4) ^ 2 + 16 * (h - 1) * (t - h - 4) +
      18 * (h - 1) + (t - h - 4) ^ 2 + 6 * (t - h - 4) + 1 := by positivity
  nlinarith only [hp]

private lemma positive_a_finish (M E h t : ℤ)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hh : 1 ≤ h) (ht : h + 4 ≤ t)
    (hscale : (t + 1) * (h * (t + 1) + 1) ≤ M)
    (hbound : E < (h + 1) * (t + 1) * M) : E ^ 3 < M ^ 5 := by
  have ht0 : 0 ≤ t := by omega
  have hp := positive_a_polynomial h t hh ht
  have hmul := mul_le_mul_of_nonneg_right hp.le (sq_nonneg (t + 1))
  have hsq := pow_le_pow_left₀
    (show 0 ≤ (t + 1) * (h * (t + 1) + 1) by positivity) hscale 2
  have hcoef : ((h + 1) * (t + 1)) ^ 3 ≤ M ^ 2 := by
    nlinarith only [hmul, hsq]
  have hc := pow_lt_pow_left₀ hbound hE (by decide : (3 : ℕ) ≠ 0)
  have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ M ^ 3 by positivity)
  nlinarith only [hc, hm]

private lemma unit_height_scale (t : ℤ) (ht : 3 ≤ t) :
    1000 * t ^ 3 < 27 * (2 * t ^ 2 + 5 * t - 1) ^ 2 := by
  have hz : 0 ≤ t - 3 := by omega
  have hp : 0 < 108 * (t - 3) ^ 4 + 836 * (t - 3) ^ 3 +
      2259 * (t - 3) ^ 2 + 2376 * (t - 3) + 648 := by positivity
  nlinarith only [hp]

/-- Every negative residue orbit satisfies the stronger cubic constant-one bound. -/
theorem negative_cube_lt
    (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1))
    (hE0 : 0 < E) : E ^ 3 < M ^ 5 := by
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
    have hbase := Sharper.negative_square H hH
    have hsq := pow_le_pow_left₀
      (show 0 ≤ 2 * H ^ 2 + 3 * H + 3 by positivity) hscale 2
    have hs : 32 * H ^ 3 < M ^ 2 := hbase.trans_le hsq
    by_cases hh2 : 2 ≤ h
    · have hratio : 2 * (h + 1) ≤ 3 * h := by omega
      have hmul := mul_le_mul_of_nonneg_right hratio
        (show 0 ≤ t * p by positivity)
      have hpHM := mul_lt_mul_of_pos_right hpM' (show 0 < H by omega)
      have hbound2 : 2 * E < 5 * H * M := by
        dsimp [H] at hpHM ⊢
        nlinarith only [h1, hmul, hpHM]
      have hc := pow_lt_pow_left₀ hbound2
        (show 0 ≤ 2 * E by positivity) (by decide : (3 : ℕ) ≠ 0)
      have hm := mul_lt_mul_of_pos_right hs (show 0 < M ^ 3 by positivity)
      have hx : 0 ≤ H ^ 3 * M ^ 3 := by positivity
      nlinarith only [hc, hm, hx]
    · have hh1 : h = 1 := by omega
      have hHt : H = t := by simp [H, hh1]
      rw [hHt] at hpre hlmul hlH
      have hscale_t : 2 * t ^ 2 + 5 * t - 1 ≤ M := by
        nlinarith only [hpre, hlmul]
      have hbound_t : 3 * E < 10 * t * M := by simpa [hHt] using hbound
      by_cases ht3 : 3 ≤ t
      · have hpoly := unit_height_scale t ht3
        have hsq_t := pow_le_pow_left₀
          (show 0 ≤ 2 * t ^ 2 + 5 * t - 1 by nlinarith [sq_nonneg t]) hscale_t 2
        have hstrong : 1000 * t ^ 3 < 27 * M ^ 2 := by
          nlinarith only [hpoly, hsq_t]
        have hc := pow_lt_pow_left₀ hbound_t
          (show 0 ≤ 3 * E by positivity) (by decide : (3 : ℕ) ≠ 0)
        have hm := mul_lt_mul_of_pos_right hstrong (show 0 < M ^ 3 by positivity)
        nlinarith only [hc, hm]
      · have ht2 : t = 2 := by omega
        have hM18 : 18 ≤ M := by
          by_contra hn
          have hM17 : M ≤ 17 := by omega
          have hl3 : l = 3 := by
            rw [ht2] at hpre hlH
            norm_num at hpre hlH
            omega
          have hdstrong' := hdstrong
          have hMeq' := hMeq
          rw [hh1, hl3] at hdstrong'
          rw [hh1, ht2, hl3] at hMeq'
          norm_num at hdstrong' hMeq'
          have hd9 : d = 9 := by omega
          have hv0 : v = 0 := by omega
          have heeq_aux := heeq
          rw [hh1, ht2, hl3, hd9, hv0] at heeq_aux
          norm_num at heeq_aux
          have heeq' : e = 6 - 9 * a := by nlinarith only [heeq_aux]
          have ha0 : a = 0 := by omega
          have hu9 : u = 9 := by
            dsimp [a] at ha0
            nlinarith only [ha0, hl3, ht2]
          nlinarith only [heeq', hend0, hh1, hu9, ha0]
        have hsmall : 3 * E < 20 * M := by simpa [ht2] using hbound_t
        have hc := pow_lt_pow_left₀ hsmall
          (show 0 ≤ 3 * E by positivity) (by decide : (3 : ℕ) ≠ 0)
        have hms : 8000 < 27 * M ^ 2 := by nlinarith only [hM18, sq_nonneg (M - 18)]
        have hm := mul_lt_mul_of_pos_right hms (show 0 < M ^ 3 by positivity)
        nlinarith only [hc, hm]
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
    have hineq : h * (l + a) < l * (v - l) := by
      have hda : d * (1 - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      nlinarith only [hfinal, hend0, hda]
    have hT : h + 4 ≤ t := by
      by_cases hl1 : l = 1
      · have hx := mul_le_mul_of_nonneg_left (show 2 ≤ 1 + a by omega)
          (show 0 ≤ h by omega)
        rw [hl1] at hineq
        nlinarith only [hineq, hx, hvt, hh]
      · have hl2 : 2 ≤ l := by omega
        omega
    exact positive_a_finish M E h t (by omega) hE0.le hh hT hscale hbound

end WeirdAbundance.OptimalNegative
