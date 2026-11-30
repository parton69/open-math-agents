/-
Optimal arithmetic abundance constant: the positive residue-orbit case.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
The signed-orbit derivation is reused from SharperAbundance. The sharp family
maximum is independently certified by SharpModelMaximum.
-/
import SharperAbundance
import SharpModelMaximum
import OptimalMonotonicity

namespace WeirdAbundance.OptimalPositive

open WeirdAbundance
set_option maxHeartbeats 2000000

/-- For ell at least two, the positive orbit is below the unit cubic scale. -/
lemma large_ell_bound (M E h t l : ℤ)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hh : 1 ≤ h) (ht : 1 ≤ t)
    (hl : 2 ≤ l) (hroom : h + 2 ≤ l + t)
    (hscale : (t + 1) * (h * l * t + h + 1) ≤ M)
    (hbound : E < (h + 1) * (t + 1) * M) : E ^ 3 < M ^ 5 := by
  have hcoef : ((h + 1) * (t + 1)) ^ 3 ≤ M ^ 2 := by
    rcases le_total t h with hth | hht
    · have hlower : h - t + 2 ≤ l := by omega
      have hm := mul_le_mul_of_nonneg_right hlower (show 0 ≤ t by omega)
      have hx := mul_nonneg (show 0 ≤ t - 1 by omega) (show 0 ≤ h - t + 1 by omega)
      have hlt : h + 1 ≤ l * t := by nlinarith only [hm, hx]
      have hm' := mul_le_mul_of_nonneg_left hlt (show 0 ≤ h by omega)
      have hD : (h + 1) ^ 2 ≤ h * l * t + h + 1 := by nlinarith only [hm']
      have hDm := mul_le_mul_of_nonneg_left hD (show 0 ≤ t + 1 by omega)
      have hMs : (t + 1) * (h + 1) ^ 2 ≤ M := hDm.trans hscale
      have hs := pow_le_pow_left₀ (show 0 ≤ (t + 1) * (h + 1) ^ 2 by positivity) hMs 2
      have htprod := mul_le_mul_of_nonneg_right
        (show t + 1 ≤ h + 1 by omega)
        (show 0 ≤ (h + 1) ^ 3 * (t + 1) ^ 2 by positivity)
      nlinarith only [hs, htprod]
    · have hx := mul_nonneg (show 0 ≤ h - 1 by omega) (show 0 ≤ l - 1 by omega)
      have hhl : 0 ≤ h * (l - 1) - 1 := by nlinarith only [hx, hl]
      have hprod := mul_nonneg hhl (show 0 ≤ t by omega)
      have hD : (h + 1) * (t + 1) ≤ h * l * t + h + 1 := by
        nlinarith only [hprod]
      have hDm := mul_le_mul_of_nonneg_left hD (show 0 ≤ t + 1 by omega)
      have hMs : (h + 1) * (t + 1) ^ 2 ≤ M := by nlinarith only [hDm, hscale]
      have hs := pow_le_pow_left₀ (show 0 ≤ (h + 1) * (t + 1) ^ 2 by positivity) hMs 2
      have hhprod := mul_le_mul_of_nonneg_right
        (show h + 1 ≤ t + 1 by omega)
        (show 0 ≤ (h + 1) ^ 2 * (t + 1) ^ 3 by positivity)
      nlinarith only [hs, hhprod]
  have hc := pow_lt_pow_left₀ hbound hE (by decide : (3 : ℕ) ≠ 0)
  have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ M ^ 3 by positivity)
  nlinarith only [hc, hm]

/-- Transfer a ratio bound without division or any nonintegral power. -/
lemma transfer_bound (M E m e : ℤ) (hM : 0 ≤ M) (hm : 0 < m)
    (hcross : E ^ 3 * m ^ 5 ≤ e ^ 3 * M ^ 5)
    (hbound : 368484741360099 * e ^ 3 ≤ 388697347592000 * m ^ 5) :
    368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5 := by
  refine le_of_mul_le_mul_right ?_ (show 0 < m ^ 5 by positivity)
  calc
    (368484741360099 * E ^ 3) * m ^ 5 =
        368484741360099 * (E ^ 3 * m ^ 5) := by ring
    _ ≤ 368484741360099 * (e ^ 3 * M ^ 5) :=
      mul_le_mul_of_nonneg_left hcross (by norm_num)
    _ = (368484741360099 * e ^ 3) * M ^ 5 := by ring
    _ ≤ (388697347592000 * m ^ 5) * M ^ 5 :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (388697347592000 * M ^ 5) * m ^ 5 := by ring

theorem positive_optimal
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
    (hE0 : 0 < E) : 368484741360099 * E ^ 3 ≤ 388697347592000 * M ^ 5 := by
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
    have hBmax : B ≤ t ^ 2 := by
      have hht : h ≤ t - 1 := by omega
      have hx := mul_le_mul_of_nonneg_right hht (show 0 ≤ t by omega)
      dsimp [B]
      nlinarith only [hx, hrt]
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
    let m0 : ℤ := (t + 1) * B + t
    let e0 : ℤ := (t + 2) * B ^ 2 + (t + 1) * B - 1
    have hdcompare := OptimalMonotonicity.d_endpoint t B d ht2 hB hdB
    rw [← hEB, ← hMB] at hdcompare
    change E ^ 3 * m0 ^ 5 ≤ e0 ^ 3 * M ^ 5 at hdcompare
    have hBcompare := OptimalMonotonicity.endpoint_ratio_increases t B (t ^ 2)
      ht2 (show 1 ≤ B by omega) hBmax
    have hmass : (t + 1) * t ^ 2 + t = SharpModelMaximum.mass t := by
      dsimp [SharpModelMaximum.mass]
      ring
    have hexcess : (t + 2) * (t ^ 2) ^ 2 + (t + 1) * t ^ 2 - 1 =
        SharpModelMaximum.excess t := by
      dsimp [SharpModelMaximum.excess]
      ring
    rw [hmass, hexcess] at hBcompare
    change e0 ^ 3 * SharpModelMaximum.mass t ^ 5 ≤
      SharpModelMaximum.excess t ^ 3 * m0 ^ 5 at hBcompare
    have ht0 : 0 < t := by omega
    have hB0 : 0 < B := by omega
    have hm0 : 0 < m0 := by dsimp [m0]; positivity
    have hmass0 : 0 < SharpModelMaximum.mass t := by
      dsimp [SharpModelMaximum.mass]
      positivity
    have hmax := SharpModelMaximum.maximum_certificate t ht2
    have hmid := transfer_bound m0 e0 (SharpModelMaximum.mass t)
      (SharpModelMaximum.excess t) hm0.le hmass0 hBcompare hmax
    exact transfer_bound M E m0 e0 (by omega) hm0 hdcompare hmid
  · have hl2 : 2 ≤ l := by omega
    have hroom' : h + 2 ≤ l + t := by omega
    have hscale' : (t + 1) * (h * l * t + h + 1) ≤ M := by
      nlinarith only [hscale]
    have hsmall := large_ell_bound M E h t l (by omega) hE0.le hh ht hl2
      hroom' hscale' hbound
    have hM5 : 0 ≤ M ^ 5 := by positivity
    nlinarith only [hsmall, hM5]

end WeirdAbundance.OptimalPositive
