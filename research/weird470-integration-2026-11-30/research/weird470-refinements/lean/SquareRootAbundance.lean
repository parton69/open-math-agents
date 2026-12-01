/-
An intrinsic square-root abundance bound for weird numbers of the form 2^k p q.
Prepared for Maurizio Parton (@parton69), with ChatGPT (GPT-6 Astra Pro), 2026-11-30.
The signed-orbit derivations are reused from GeneralAbundance, OptimalPositive,
and OptimalNegative. The new quadratic comparison works in both excess regimes.
Released under Apache-2.0.
-/
import SmallOffset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WeirdAbundance.SquareRoot

set_option maxHeartbeats 3000000

/-- A common quadratic comparison once the orbit height is controlled. -/
private lemma square_lt_product (M p q E A r : ℤ)
    (hM : 0 < M) (hp : 0 < p) (hE : 0 < E)
    (hbound : E < A * p) (hq : r * p < q) (hscale : A ^ 2 ≤ M * r) :
    E ^ 2 < M * p * q := by
  have hc := pow_lt_pow_left₀ hbound hE.le (by decide : (2 : ℕ) ≠ 0)
  have hs := mul_le_mul_of_nonneg_right hscale (sq_nonneg p)
  have hlast := mul_lt_mul_of_pos_left hq (mul_pos hM hp)
  calc
    E ^ 2 < (A * p) ^ 2 := hc
    _ = A ^ 2 * p ^ 2 := mul_pow A p 2
    _ ≤ (M * r) * p ^ 2 := hs
    _ = (M * p) * (r * p) := by ring
    _ < M * p * q := hlast

/-- The positive orbit always has sufficient mass for the quadratic estimate. -/
private lemma positive_scale (M h t l : ℤ)
    (hh : 1 ≤ h) (ht : 1 ≤ t) (hl : 1 ≤ l)
    (hroom : h + 2 ≤ l + t)
    (hscale : (t + 1) * (h * l * t + h + 1) ≤ M) :
    t * (h + 1) ^ 2 ≤ M := by
  have hh0 : 0 ≤ h := by omega
  have ht0 : 0 ≤ t := by omega
  have hl0 : 0 ≤ l - 1 := by omega
  rcases le_total h t with hht | hth
  · have hth0 : 0 ≤ t - h := by omega
    have hx : 0 ≤ h * t * (t - h) := by positivity
    have hy : 0 ≤ (t + 1) * h * t * (l - 1) := by positivity
    nlinarith only [hscale, hx, hy, hh]
  · have hlo : h - t + 2 ≤ l := by omega
    have hm := mul_le_mul_of_nonneg_right hlo (show 0 ≤ t by omega)
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega)
      (show 0 ≤ h - t + 1 by omega)
    have hlt : h + 1 ≤ l * t := by nlinarith only [hm, hx]
    have hmul := mul_le_mul_of_nonneg_left hlt (show 0 ≤ h by omega)
    have hinner : (h + 1) ^ 2 ≤ h * l * t + h + 1 := by nlinarith only [hmul]
    have hscaled := mul_le_mul_of_nonneg_left hinner (show 0 ≤ t + 1 by omega)
    nlinarith only [hscaled, hscale, sq_nonneg (h + 1)]

/-- The nonpositive auxiliary-parameter case needs no exceptional height cases. -/
private lemma negative_nonpositive_scale (h t : ℤ) (hh : 1 ≤ h) (ht : 2 ≤ t) :
    (t * (h + 1)) ^ 2 ≤ (2 * (h * t) ^ 2 + 3 * (h * t) + 3) * (t - 1) := by
  have hH : 0 ≤ h - 1 := by omega
  have hT : 0 ≤ t - 2 := by omega
  have hp : 0 < 2 * (h - 1) ^ 2 * (t - 2) ^ 3 +
      9 * (h - 1) ^ 2 * (t - 2) ^ 2 + 12 * (h - 1) ^ 2 * (t - 2) +
      4 * (h - 1) ^ 2 + 4 * (h - 1) * (t - 2) ^ 3 +
      19 * (h - 1) * (t - 2) ^ 2 + 25 * (h - 1) * (t - 2) +
      6 * (h - 1) + 2 * (t - 2) ^ 3 + 9 * (t - 2) ^ 2 + 12 * (t - 2) + 1 := by
    positivity
  nlinarith only [hp]

/-- The positive auxiliary-parameter case has the same quadratic mass inequality. -/
private lemma negative_positive_scale (h t : ℤ) (hh : 1 ≤ h) (ht : h + 3 ≤ t) :
    (t * (h + 1)) ^ 2 ≤ ((t + 1) * (h * (t + 1) + 1)) * (t - 1) := by
  have hH : 0 ≤ h - 1 := by omega
  have hT : 0 ≤ t - h - 3 := by omega
  have hp : 0 < (h - 1) ^ 3 * (t - h - 3) + 2 * (h - 1) ^ 3 +
      2 * (h - 1) ^ 2 * (t - h - 3) ^ 2 +
      13 * (h - 1) ^ 2 * (t - h - 3) + 17 * (h - 1) ^ 2 +
      (h - 1) * (t - h - 3) ^ 3 + 12 * (h - 1) * (t - h - 3) ^ 2 +
      43 * (h - 1) * (t - h - 3) + 42 * (h - 1) +
      (t - h - 3) ^ 3 + 10 * (t - h - 3) ^ 2 + 31 * (t - h - 3) + 26 := by
    positivity
  nlinarith only [hp]

/-- Positive signed residue orbits obey the intrinsic quadratic bound. -/
theorem positive_square_lt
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
    (hE0 : 0 < E) : E ^ 2 < M * p * q := by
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
  have hEc : E = (h * t + r + 1) * p - e := by
    rw [hEeq]
    nlinarith only [hMeq]
  have h1 : E < t * (h + 1) * p := by
    have hm := mul_le_mul_of_nonneg_right (show r + 1 ≤ t by omega) hp0.le
    nlinarith only [hm, hEc, he0]
  have hroom' : h + 2 ≤ l + t := by omega
  have hscale' : (t + 1) * (h * l * t + h + 1) ≤ M := by
    nlinarith only [hscale]
  have hunit := positive_scale M h t l hh ht hl hroom' hscale'
  have hscaled := mul_le_mul_of_nonneg_right hunit (show 0 ≤ t by omega)
  have hunit' : (t * (h + 1)) ^ 2 ≤ M * t := by nlinarith only [hscaled]
  have hqlo : t * p < q := by nlinarith only [hqeq, hs0]
  exact square_lt_product M p q E (t * (h + 1)) t (by omega) hp0 hE0 h1 hqlo hunit'

/-- Negative signed residue orbits obey the same intrinsic quadratic bound. -/
theorem negative_square_lt
    (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1))
    (hE0 : 0 < E) : E ^ 2 < M * p * q := by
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
  have hqlo : (t - 1) * p < q := by nlinarith only [hqeq, hud, hp, hM]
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
    have hscale' : 2 * (h * t) ^ 2 + 3 * (h * t) + 3 ≤ M := by
      simpa only [H] using hscale
    have hscaled := mul_le_mul_of_nonneg_right hscale' (show 0 ≤ t - 1 by omega)
    have hunit := (negative_nonpositive_scale h t hh ht).trans hscaled
    exact square_lt_product M p q E (t * (h + 1)) (t - 1)
      (by omega) hp0 hE0 h1 hqlo hunit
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
    have hT : h + 3 ≤ t := by omega
    have hscaled := mul_le_mul_of_nonneg_right hscale (show 0 ≤ t - 1 by omega)
    have hunit := (negative_positive_scale h t hh hT).trans hscaled
    exact square_lt_product M p q E (t * (h + 1)) (t - 1)
      (by omega) hp0 hE0 h1 hqlo hunit

/-- Every ordered block-free tuple obeys the bound, including the small-excess regime. -/
theorem block_free_square_lt {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) : E ^ 2 < M * p * q := by
  by_cases hEq : E < q
  · have hq0 : 0 < q := by omega
    have hqM : M < q := by omega
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega) hq0.le
    have hdq : M < d * q := by nlinarith only [hmul, hqM]
    have hEp : E < M * p := by nlinarith only [hE, hdq]
    have hfirst : E ^ 2 < E * q := by
      simpa only [pow_two] using mul_lt_mul_of_pos_left hEq hE0
    exact hfirst.trans (mul_lt_mul_of_pos_right hEp hq0)
  · have hEq' : q ≤ E := by omega
    obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hE0 hfree hEq'
    by_cases hs : 0 ≤ o.s
    · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
      exact positive_square_lt M d p q E o.h o.s o.e hM hd hdM hp hq hE
        o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_lt hslo
        o.q_congr o.e_congr hE0
    · have hs' : o.s ≤ 0 := by omega
      have hslo : 2 ≤ -o.s := by simpa only [abs_of_nonpos hs'] using o.abs_lower
      apply negative_square_lt M d p q E o.h (-o.s) o.e hM hd hdM hp hq hE
        o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt
      · nlinarith only [o.end_pos]
      · exact hslo
      · simpa only [sub_eq_add_neg] using o.q_congr
      · have heq : o.e + d * (-o.s - 1) = -(d * (o.s + 1) - o.e) := by ring
        rw [heq]
        exact dvd_neg.mpr o.e_congr
      · exact hE0

open Finset

/-- The intrinsic quadratic estimate for genuine weird numbers of the prime form. -/
theorem weird_abundance_square_lt_core (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 2 <
        ((2 : ℤ) ^ (k + 1) - 1) * (p : ℤ) * q := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  change E ^ 2 < M * p * q
  exact block_free_square_lt hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M))
    (by exact_mod_cast hpq) hE hE0 hfree

/-- The excess squared is strictly below 2n-pq for every weird 2^k p q. -/
theorem weird_abundance_square_lt_refined (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 2 <
        2 * ((2 ^ k * p * q : ℕ) : ℤ) - (p : ℤ) * q := by
  have h := weird_abundance_square_lt_core k p q hk hp hq hpodd hqodd hpq hw
  have hidentity : ((2 : ℤ) ^ (k + 1) - 1) * (p : ℤ) * q =
      2 * ((2 ^ k * p * q : ℕ) : ℤ) - (p : ℤ) * q := by
    push_cast
    rw [pow_succ]
    ring
  rwa [hidentity] at h

/-- In particular, the abundance is less than sqrt(2n), without a regime hypothesis. -/
theorem weird_abundance_square_lt (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 2 <
        2 * ((2 ^ k * p * q : ℕ) : ℤ) := by
  have h := weird_abundance_square_lt_refined k p q hk hp hq hpodd hqodd hpq hw
  have hpq0 : (0 : ℤ) < (p : ℤ) * q := by
    exact mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)
  exact h.trans (by linarith only [hpq0])

end WeirdAbundance.SquareRoot
