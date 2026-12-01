import PrimeCoreAbundance

/-!
# Quantitative convergence to the unit cubic coefficient

This module retains the energy bound already proved inside the original
near-cube divisor argument, and uses it to give an asymptotically unit upper
coefficient for every core in the high-excess arithmetic model.

The orbit proof below is copied from the verified PrimeCoreAbundance module
of our 30 November 2026 package, with only its output strengthened to retain
`E < t*(t+1)*M`. The new ratio and uniform asymptotic consequences follow.
No primality or dyadic assumption is used in the arithmetic result; the
actual-weird bridge retains all the usual prime-factor hypotheses.
-/

namespace WeirdAbundance.Asymptotic

open PrimeCore

set_option maxHeartbeats 2000000

theorem positive_supercritical_with_bound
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
    (hE0 : 0 < E) (hsuper : M ^ 5 ≤ E ^ 3) :
    ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 ∧
      E < t * (t + 1) * M := by
  revert hsuper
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
  have htd : t * d < M := by
    have hhpos : 0 < t * h := by positivity
    nlinarith only [hMeq, hhpos, hl, hr]
  have htmul := mul_lt_mul_of_pos_left htd (show 0 < h + 1 by omega)
  have hbound : E < (h + 1) * (t + 1) * M := by
    rw [hp] at h1
    nlinarith only [h1, htmul]
  by_cases hlone : l = 1
  · subst l
    have hhr : h ≤ r := by omega
    have ht2 : 2 ≤ t := by omega
    have hdlarge : t + 1 < d := by omega
    have ha0 : a = 0 := by
      by_contra hn
      have ha1 : 1 ≤ a := by omega
      have hda := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ d by omega)
      have hpos : 0 ≤ h * (1 + a) := by positivity
      have hrt' : r + 1 ≤ t := by omega
      nlinarith only [hda, hdlarge, hineq, hrt', hpos]
    let B : ℤ := h * t + r + 1
    have hB : t + 2 ≤ B := by
      have hx := mul_le_mul_of_nonneg_right hh (show 0 ≤ t by omega)
      dsimp [B]
      nlinarith only [hx, hhr, hh]
    have heB : e = d - B := by
      dsimp [B]
      rw [ha0] at heeq
      nlinarith only [heeq]
    have hdB : B + 1 ≤ d := by omega
    have hMB : M = t * d + B := by
      dsimp [B]
      nlinarith only [hMeq]
    have hEB : E = ((t + 1) * B - 1) * d + B ^ 2 + B := by
      have hx : E = B * p - e := by simpa only [B] using hEc
      rw [hp, hMB, heB] at hx
      nlinarith only [hx]
    by_cases hht : h = t - 1
    · have hrmax : r = t - 1 := by omega
      have hBsquare : B = t ^ 2 := by dsimp [B]; rw [hht, hrmax]; ring
      have hMmul : M = t * (d + t) := by rw [hMB, hBsquare]; ring
      have hdmin : t ^ 2 + 1 ≤ d := by rw [hBsquare] at hdB; exact hdB
      have hmul := mul_le_mul_of_nonneg_left hdmin (show 0 ≤ t by omega)
      have hmass : t ^ 3 + t ^ 2 + t ≤ M := by nlinarith only [hmul, hMmul]
      have htM : t < M := by
        have hcube : 0 < t ^ 3 := by positivity
        nlinarith only [hmass, hcube, sq_nonneg t]
      have hbound' : E < t * (t + 1) * M := by
        rw [hht] at hbound
        simpa only [sub_add_cancel] using hbound
      intro hsuper
      refine ⟨t, ht2, htM, ⟨d + t, hMmul⟩, hmass, ?_, hbound'⟩
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ M ^ 3 by positivity)
      calc
        M ^ 2 * M ^ 3 = M ^ 5 := by ring
        _ ≤ E ^ 3 := hsuper
        _ < (t * (t + 1) * M) ^ 3 :=
          pow_lt_pow_left₀ hbound' hE0.le (by decide : (3 : ℕ) ≠ 0)
        _ = (t * (t + 1)) ^ 3 * M ^ 3 := mul_pow _ _ _
    · have hhtsmall : h ≤ t - 2 := by omega
      have hBh := mul_le_mul_of_nonneg_right hhtsmall (show 0 ≤ t by omega)
      have hBsmall : B ≤ t ^ 2 - t := by dsimp [B]; nlinarith only [hBh, hrt]
      let m0 : ℤ := (t + 1) * B + t
      let e0 : ℤ := (t + 2) * B ^ 2 + (t + 1) * B - 1
      have hdcompare := OptimalMonotonicity.d_endpoint t B d ht2 hB hdB
      rw [← hEB, ← hMB] at hdcompare
      change E ^ 3 * m0 ^ 5 ≤ e0 ^ 3 * M ^ 5 at hdcompare
      have hBcompare := OptimalMonotonicity.endpoint_ratio_increases
        t B (t ^ 2 - t) ht2 (by linarith only [hB, ht2]) hBsmall
      change e0 ^ 3 * ((t + 1) * (t ^ 2 - t) + t) ^ 5 ≤
        ((t + 2) * (t ^ 2 - t) ^ 2 + (t + 1) * (t ^ 2 - t) - 1) ^ 3 * m0 ^ 5
        at hBcompare
      have ht0 : 0 < t := by linarith only [ht2]
      have hB0 : 0 < B := by linarith only [hB, ht2]
      have hm0 : 0 < m0 := by dsimp [m0]; positivity
      have hC : 0 < t ^ 2 - t := by linarith only [hBsmall, hB0]
      have hCmass : 0 < (t + 1) * (t ^ 2 - t) + t := by positivity
      have hmid := transfer_unit_lt hm0 hCmass hBcompare (endpoint_unit_lt t ht2)
      have hsmall := transfer_unit_lt (by linarith only [hM] : 0 < M) hm0 hdcompare hmid
      intro hsuper
      exact False.elim ((not_lt_of_ge hsuper) hsmall)
  · have hl2 : 2 ≤ l := by omega
    have hroom' : h + 2 ≤ l + t := by omega
    have hscale' : (t + 1) * (h * l * t + h + 1) ≤ M := by
      nlinarith only [hscale]
    have hsmall := OptimalPositive.large_ell_bound M E h t l (by linarith only [hM]) hE0.le hh ht hl2
      hroom' hscale' hbound
    intro hsuper
    exact False.elim ((not_lt_of_ge hsuper) hsmall)

/-- In the high-excess arithmetic model, a supercritical cubic ratio requires
a proper divisor in an explicit interval near the cube root of M. -/
theorem supercritical_with_bound {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hsuper : M ^ 5 ≤ E ^ 3) :
    ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 ∧
      E < t * (t + 1) * M := by
  obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hE0 hfree hEq
  by_cases hs : 0 ≤ o.s
  · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
    exact positive_supercritical_with_bound M d p q E o.h o.s o.e hM hd hdM hp hq hE
      o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_lt hslo
      o.q_congr o.e_congr hE0 hsuper
  · have hs' : o.s ≤ 0 := (lt_of_not_ge hs).le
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
    exact False.elim ((not_lt_of_ge hsuper) hneg)

/-- The retained orbit estimate bounds the excess ratio by `1+1/t`. -/
lemma ratio_of_witness {M E t : ℤ} (hM : 0 < M) (hE : 0 ≤ E)
    (ht : 2 ≤ t) (hmass : t ^ 3 + t ^ 2 + t ≤ M)
    (hbound : E < t * (t + 1) * M) :
    t * E ^ 3 < (t + 1) * M ^ 5 := by
  have ht0 : 0 < t := by omega
  have hscale : t ^ 2 * (t + 1) < M := by nlinarith only [hmass, ht0]
  have hcube := pow_lt_pow_left₀ hbound hE (by decide : (3 : ℕ) ≠ 0)
  have hsquare := pow_lt_pow_left₀ hscale
    (by positivity : 0 ≤ t ^ 2 * (t + 1)) (by decide : (2 : ℕ) ≠ 0)
  calc
    t * E ^ 3 < t * (t * (t + 1) * M) ^ 3 :=
      mul_lt_mul_of_pos_left hcube ht0
    _ = ((t + 1) * (t ^ 2 * (t + 1)) ^ 2) * M ^ 3 := by ring
    _ < ((t + 1) * M ^ 2) * M ^ 3 :=
      mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hsquare (by omega)) (by positivity)
    _ = (t + 1) * M ^ 5 := by ring

/-- The near-cube interval puts t above any integral cubic scale below M. -/
lemma scale_le_witness {M t r : ℤ} (_hM : 0 ≤ M) (ht : 2 ≤ t)
    (_hr : 1 ≤ r) (hrM : r ^ 3 ≤ M)
    (hupper : M ^ 2 < (t * (t + 1)) ^ 3) : r ≤ t := by
  by_contra hn
  have htr : t + 1 ≤ r := by omega
  have hc := pow_le_pow_left₀ (by omega : 0 ≤ t + 1) htr 3
  have hmass : (t + 1) ^ 3 ≤ M := hc.trans hrM
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (t + 1) ^ 3) hmass 2
  have hprod : t * (t + 1) ≤ (t + 1) ^ 2 := by nlinarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ t * (t + 1)) hprod 3
  nlinarith only [hupper, hs, hp]

/-- A positive quadratic identity improves the integer denominator to t+2. -/
lemma ratio_of_witness_shifted {M E t : ℤ} (hM : 0 < M) (hE : 0 ≤ E)
    (ht : 2 ≤ t) (hmass : t ^ 3 + t ^ 2 + t ≤ M)
    (hbound : E < t * (t + 1) * M) :
    (t + 2) * E ^ 3 < (t + 3) * M ^ 5 := by
  have ht0 : 0 < t := by omega
  have hscale : t * (t ^ 2 + t + 1) ≤ M := by nlinarith only [hmass]
  have hcube := pow_lt_pow_left₀ hbound hE (by decide : (3 : ℕ) ≠ 0)
  have hsquare := pow_le_pow_left₀
    (by positivity : 0 ≤ t * (t ^ 2 + t + 1)) hscale 2
  have hpositive : 0 < 4 * t ^ 2 + 5 * t + 3 := by positivity
  have hpoly : t * (t + 2) * (t + 1) ^ 3 <
      (t + 3) * (t ^ 2 + t + 1) ^ 2 := by nlinarith only [hpositive]
  calc
    (t + 2) * E ^ 3 < (t + 2) * (t * (t + 1) * M) ^ 3 :=
      mul_lt_mul_of_pos_left hcube (by omega)
    _ = (t ^ 2 * (t * (t + 2) * (t + 1) ^ 3)) * M ^ 3 := by ring
    _ < (t ^ 2 * ((t + 3) * (t ^ 2 + t + 1) ^ 2)) * M ^ 3 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpoly (by positivity))
        (by positivity)
    _ = ((t + 3) * (t * (t ^ 2 + t + 1)) ^ 2) * M ^ 3 := by ring
    _ ≤ ((t + 3) * M ^ 2) * M ^ 3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsquare (by omega)) (by positivity)
    _ = (t + 3) * M ^ 5 := by ring

/-- A root-free polynomial remainder bound with leading coefficient one. -/
lemma remainder_of_witness {M E t : ℤ} (hM : 0 < M) (hE : 0 ≤ E)
    (ht : 2 ≤ t) (hmass : t ^ 3 + t ^ 2 + t ≤ M)
    (hupper : M ^ 2 < (t * (t + 1)) ^ 3)
    (hbound : E < t * (t + 1) * M) (hsuper : M ^ 5 ≤ E ^ 3) :
    (E ^ 3 - M ^ 5) ^ 3 < M ^ 14 := by
  let D := E ^ 3 - M ^ 5
  have hD : 0 ≤ D := sub_nonneg.mpr hsuper
  have hratio := ratio_of_witness_shifted hM hE ht hmass hbound
  have hlinear : (t + 2) * D < M ^ 5 := by dsimp [D]; nlinarith only [hratio]
  have hcube := pow_lt_pow_left₀ hlinear
    (by positivity : 0 ≤ (t + 2) * D) (by decide : (3 : ℕ) ≠ 0)
  have hMcube : M < (t + 2) ^ 3 := by
    by_contra hn
    have h := scale_le_witness hM.le ht (by omega : 1 ≤ t + 2)
      (le_of_not_gt hn) hupper
    omega
  have hproduct : M * D ^ 3 < M * M ^ 14 := calc
    M * D ^ 3 ≤ (t + 2) ^ 3 * D ^ 3 :=
      mul_le_mul_of_nonneg_right hMcube.le (by positivity)
    _ = ((t + 2) * D) ^ 3 := (mul_pow _ _ _).symm
    _ < (M ^ 5) ^ 3 := hcube
    _ = M * M ^ 14 := by ring
  exact lt_of_mul_lt_mul_left hproduct hM.le

/-- At every cubic scale r³≤M the upper cubic coefficient is at most 1+1/r.
In particular the asymptotic upper coefficient is one, even for unrestricted
arithmetic cores. The high-excess assumption q≤E remains essential. -/
theorem block_free_asymptotic_cubic {M d p q E r : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (hr : 1 ≤ r) (hrM : r ^ 3 ≤ M) :
    r * E ^ 3 < (r + 1) * M ^ 5 := by
  have hM0 : 0 < M := by omega
  by_cases hs : E ^ 3 < M ^ 5
  · have h := mul_lt_mul_of_pos_left hs (by omega : 0 < r)
    have hm : 0 < M ^ 5 := by positivity
    nlinarith only [h, hm]
  · have hsuper : M ^ 5 ≤ E ^ 3 := le_of_not_gt hs
    obtain ⟨t, ht, _, _, hmass, hupper, hbound⟩ :=
      supercritical_with_bound hM hd hdM hp hq hE hE0 hfree hEq hsuper
    have hrt : r ≤ t := scale_le_witness hM0.le ht hr hrM hupper
    have hratio := ratio_of_witness hM0 hE0.le ht hmass hbound
    have hmono := mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hsuper)
    nlinarith only [hratio, hmono]

/-- A sharper quantitative coefficient with denominator r+2. -/
theorem block_free_asymptotic_cubic_shifted {M d p q E r : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (hr : 1 ≤ r) (hrM : r ^ 3 ≤ M) :
    (r + 2) * E ^ 3 < (r + 3) * M ^ 5 := by
  have hM0 : 0 < M := by omega
  by_cases hs : E ^ 3 < M ^ 5
  · have h := mul_lt_mul_of_pos_left hs (by omega : 0 < r + 2)
    have hm : 0 < M ^ 5 := by positivity
    nlinarith only [h, hm]
  · have hsuper : M ^ 5 ≤ E ^ 3 := le_of_not_gt hs
    obtain ⟨t, ht, _, _, hmass, hupper, hbound⟩ :=
      supercritical_with_bound hM hd hdM hp hq hE hE0 hfree hEq hsuper
    have hrt : r ≤ t := scale_le_witness hM0.le ht hr hrM hupper
    have hratio := ratio_of_witness_shifted hM0 hE0.le ht hmass hbound
    have hmono := mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hsuper)
    nlinarith only [hratio, hmono]

/-- Uniform explicit remainder form of the asymptotically unit cubic bound. -/
theorem block_free_cubic_remainder {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    (E ^ 3 - M ^ 5) ^ 3 < M ^ 14 := by
  have hM0 : 0 < M := by omega
  by_cases hs : E ^ 3 < M ^ 5
  · have hnegative : (E ^ 3 - M ^ 5) ^ 3 ≤ 0 := calc
      _ = (E ^ 3 - M ^ 5) * (E ^ 3 - M ^ 5) ^ 2 := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sq_nonneg _)
    exact hnegative.trans_lt (by positivity)
  · have hsuper : M ^ 5 ≤ E ^ 3 := le_of_not_gt hs
    obtain ⟨t, ht, _, _, hmass, hupper, hbound⟩ :=
      supercritical_with_bound hM hd hdM hp hq hE hE0 hfree hEq hsuper
    exact remainder_of_witness hM0 hE0.le ht hmass hupper hbound hsuper

/-- The asymptotic arithmetic coefficient bound for actual weird prime tuples. -/
theorem weird_asymptotic_cubic (k p q : ℕ) (r : ℤ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ))
    (hr : 1 ≤ r) (hrM : r ^ 3 ≤ (2 : ℤ) ^ (k + 1) - 1) :
    r * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
      (r + 1) * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  exact block_free_asymptotic_cubic hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree hEq hr hrM

/-- Root-free remainder estimate for actual weird prime tuples. -/
theorem weird_cubic_remainder (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    (((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 -
        ((2 : ℤ) ^ (k + 1) - 1) ^ 5) ^ 3 <
      ((2 : ℤ) ^ (k + 1) - 1) ^ 14 := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  exact block_free_cubic_remainder hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree hEq

/-- The shifted quantitative coefficient for actual weird prime tuples. -/
theorem weird_asymptotic_cubic_shifted (k p q : ℕ) (r : ℤ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ))
    (hr : 1 ≤ r) (hrM : r ^ 3 ≤ (2 : ℤ) ^ (k + 1) - 1) :
    (r + 2) * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
      (r + 3) * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  exact block_free_asymptotic_cubic_shifted hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree hEq hr hrM

#print axioms block_free_asymptotic_cubic
#print axioms block_free_asymptotic_cubic_shifted
#print axioms block_free_cubic_remainder
#print axioms weird_asymptotic_cubic
#print axioms weird_asymptotic_cubic_shifted
#print axioms weird_cubic_remainder

end WeirdAbundance.Asymptotic

