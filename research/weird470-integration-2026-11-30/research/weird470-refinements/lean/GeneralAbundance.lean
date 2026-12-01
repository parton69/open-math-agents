/-
Subquadratic abundance outside the small-excess regime.
Prepared for Maurizio Parton (@parton69), with ChatGPT (GPT-6 Astra Pro), 2026-11-30.
The divisor-block setup is from Iannucci (2015). The general residue-orbit
construction adapts the earlier IannucciBound proof in this repository.
Released under Apache-2.0.
-/
import IannucciBound

namespace WeirdAbundance.General

open WeirdAbundance
set_option maxHeartbeats 4000000

structure GeneralOrbit (M d p q E : ℤ) where
  h : ℤ
  s : ℤ
  e : ℤ
  h_pos : 1 ≤ h
  e_pos : 0 < e
  e_lt : e < d
  end_pos : 0 < e + h * s
  end_lt : e + h * s < d
  q_congr : p ∣ q - s
  e_congr : p ∣ d * (s + 1) - e
  E_congr : p ∣ E + e
  rem_nonneg : 0 ≤ E - h * q
  rem_lt : E - h * q < q
  abs_lower : 2 ≤ |s|
  span : h * |s| ≤ d - 2

private lemma small_dvd_zero {p x : ℤ} (hp : 0 < p)
    (hlo : -p < x) (hhi : x < p) (hdvd : p ∣ x) : x = 0 := by
  obtain ⟨z, rfl⟩ := hdvd
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hz' : z ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hz' hp.le
    nlinarith
  · simp [hz]
  · have hz' : 1 ≤ z := by omega
    have hmul := mul_le_mul_of_nonneg_left hz' hp.le
    nlinarith

private lemma abundance_lt_Mp {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) : E < M * p := by
  have hq0 : 0 < q := by omega
  have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hq0.le
  nlinarith

private lemma abundance_lt_Mq {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) : E < M * q := by
  have hq0 : 0 < q := by omega
  have hmul := mul_le_mul_of_nonneg_left (show p + 1 ≤ q by omega)
    (show 0 ≤ M by omega)
  have hdq : 0 < d * q := mul_pos (by omega) hq0
  nlinarith

private lemma residual_gap {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hfree : BlockFree M p q E)
    {c : ℤ} (hc : 0 ≤ c) (hcE : c * q ≤ E) :
    M < (E - c * q) % p := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hnum : 0 ≤ E - c * q := by omega
  have hmod0 := Int.emod_nonneg (E - c * q) (ne_of_gt hp0)
  have hdiv0 := Int.ediv_nonneg hnum hp0.le
  have hmodid := Int.emod_add_mul_ediv (E - c * q) p
  have hEp := abundance_lt_Mp hM hd hp hq hE
  have hEq := abundance_lt_Mq hM hd hp hq hE
  have hcle : c ≤ M := by
    by_contra h
    have hcm : M < c := by omega
    have hmul := mul_lt_mul_of_pos_right hcm hq0
    omega
  have hble : (E - c * q) / p ≤ M := by
    by_contra h
    have hbm : M < (E - c * q) / p := by omega
    have hmul := mul_lt_mul_of_pos_left hbm hp0
    have hcq := mul_nonneg hc hq0.le
    nlinarith
  by_contra h
  exact hfree ⟨(E - c * q) % p, (E - c * q) / p, c,
    hmod0, by omega, hdiv0, hble, hc, hcle, by nlinarith⟩

/-- A block-free excess at least q has a constant signed residue orbit. -/
lemma general_orbit {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    Nonempty (GeneralOrbit M d p q E) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let h : ℤ := E / q
  have hh0 : 0 ≤ h := Int.ediv_nonneg hE0.le hq0.le
  have hremid := Int.emod_add_mul_ediv E q
  have hrem0 : 0 ≤ E - h * q := by
    have := Int.emod_nonneg E (ne_of_gt hq0)
    dsimp [h]
    nlinarith
  have hremq : E - h * q < q := by
    have := Int.emod_lt_of_pos E hq0
    dsimp [h]
    nlinarith
  have hh1 : 1 ≤ h := by
    by_contra hn
    have : h = 0 := by omega
    simp only [this, zero_mul, sub_zero] at hremq
    omega
  let rho : ℤ → ℤ := fun c => p - (E - c * q) % p
  have hrho_bounds : ∀ c : ℤ, 0 ≤ c → c ≤ h → 0 < rho c ∧ rho c < d := by
    intro c hc0 hch
    have hcE : c * q ≤ E := by
      have hmul := mul_le_mul_of_nonneg_right hch hq0.le
      nlinarith
    have hgap := residual_gap hM hd hp hq hE hfree hc0 hcE
    have hmodlt := Int.emod_lt_of_pos (E - c * q) hp0
    dsimp [rho]
    omega
  have hrho_div : ∀ c : ℤ, p ∣ rho c + E - c * q := by
    intro c
    refine ⟨1 + (E - c * q) / p, ?_⟩
    have := Int.emod_add_mul_ediv (E - c * q) p
    dsimp [rho]
    nlinarith
  have hstep_div : ∀ c : ℤ, p ∣ (rho (c + 1) - rho c) - q := by
    intro c
    have heq : (rho (c + 1) - rho c) - q =
        (rho (c + 1) + E - (c + 1) * q) - (rho c + E - c * q) := by ring
    rw [heq]
    exact dvd_sub (hrho_div (c + 1)) (hrho_div c)
  let s : ℤ := rho 1 - rho 0
  have hsdiv : p ∣ s - q := by simpa [s] using hstep_div 0
  have hqdiv : p ∣ q - s := by
    rw [show q - s = -(s - q) by ring]
    exact dvd_neg.mpr hsdiv
  have hb0 := hrho_bounds 0 (by omega) (by omega)
  have hb1 := hrho_bounds 1 (by omega) hh1
  have hconstant : ∀ c : ℤ, 0 ≤ c → c + 1 ≤ h → rho (c + 1) - rho c = s := by
    intro c hc0 hch
    have hb := hrho_bounds c hc0 (by omega)
    have hb' := hrho_bounds (c + 1) (by omega) hch
    have hdiv : p ∣ (rho (c + 1) - rho c) - s := by
      rw [show (rho (c + 1) - rho c) - s =
        ((rho (c + 1) - rho c) - q) - (s - q) by ring]
      exact dvd_sub (hstep_div c) hsdiv
    have hz := small_dvd_zero hp0 (show -p < (rho (c + 1) - rho c) - s by
      dsimp [s]; omega) (show (rho (c + 1) - rho c) - s < p by
      dsimp [s]; omega) hdiv
    omega
  have hlinear : ∀ n : ℕ, (n : ℤ) ≤ h → rho n = rho 0 + (n : ℤ) * s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn0 : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
      have hn' : (n : ℤ) + 1 ≤ h := by simpa using hn
      have hprev := ih (show (n : ℤ) ≤ h by omega)
      have hstep := hconstant n hn0 hn'
      simp only [Nat.cast_add, Nat.cast_one] at *
      nlinarith
  have hlinearh : rho h = rho 0 + h * s := by
    have heq : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh0
    have := hlinear h.toNat (by omega)
    simpa only [heq] using this
  let e : ℤ := rho 0
  have he0 : 0 < e := hb0.1
  have hed : e < d := hb0.2
  have hend : 0 < e + h * s ∧ e + h * s < d := by
    simpa only [hlinearh] using hrho_bounds h hh0 (le_refl h)
  have hEdiv : p ∣ E + e := by simpa [e, add_comm] using hrho_div 0
  have hediv : p ∣ d * (s + 1) - e := by
    have hi : E + d * (q + 1) = p * (M + 1) := by nlinarith
    have hmul : p ∣ d * (q - s) := dvd_mul_of_dvd_right hqdiv d
    have heq : d * (s + 1) - e = p * (M + 1) - (E + e) - d * (q - s) := by
      nlinarith only [hi]
    rw [heq]
    exact dvd_sub (dvd_sub (dvd_mul_right p (M + 1)) hEdiv) hmul
  have hsne0 : s ≠ 0 := by
    intro hs
    have hediv' : p ∣ d - e := by simpa [hs] using hediv
    have := small_dvd_zero hp0 (by omega) (by omega) hediv'
    omega
  have hsne1 : s ≠ 1 := by
    intro hs
    have hediv' : p ∣ 2 * d - e := by simpa [hs, mul_comm] using hediv
    have := small_dvd_zero hp0 (by omega) (by omega) hediv'
    omega
  have hsnen1 : s ≠ -1 := by
    intro hs
    have hediv' : p ∣ -e := by simpa [hs] using hediv
    have := small_dvd_zero hp0 (by omega) (by omega) hediv'
    omega
  have hslow : 2 ≤ |s| := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      omega
    · rw [abs_of_nonpos hs]
      omega
  have hspan : h * |s| ≤ d - 2 := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      omega
    · rw [abs_of_nonpos hs]
      nlinarith [hend.1, hend.2]
  exact ⟨⟨h, s, e, hh1, he0, hed, hend.1, hend.2, hqdiv, hediv,
    hEdiv, hrem0, hremq, hslow, hspan⟩⟩

/-- A purely polynomial growth estimate for the positive-step parameters. -/
lemma positive_growth (M h t l : ℤ)
    (hM : 0 ≤ M) (hh : 1 ≤ h) (ht : 1 ≤ t) (hl : 1 ≤ l)
    (hht : h + 2 ≤ l + t) (hscale : h * l * t ^ 2 ≤ M) :
    (h * t) ^ 3 ≤ M ^ 2 := by
  have hlt : l + t - 1 ≤ l * t := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t - 1)]
  have hll : l * t ≤ l ^ 2 * t := by
    have hx := mul_nonneg (show 0 ≤ l - 1 by omega) (show 0 ≤ l * t by positivity)
    nlinarith only [hx]
  have hprod : h ≤ l ^ 2 * t := by omega
  have h1 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ h ^ 2 * t ^ 3 by positivity)
  have h2 := pow_le_pow_left₀ (show 0 ≤ h * l * t ^ 2 by positivity) hscale 2
  nlinarith only [h1, h2]

/-- Convert the product estimate into the abundance estimate. -/
lemma cubic_finish (M E h t : ℤ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hprod : (h * t) ^ 3 ≤ M ^ 2)
    (hbound : E < 4 * (h * t) * M) : E ^ 3 < 64 * M ^ 5 := by
  have hc := pow_lt_pow_left₀ hbound hE (show (3 : ℕ) ≠ 0 by decide)
  have hm := mul_le_mul_of_nonneg_right hprod (show 0 ≤ 64 * M ^ 3 by positivity)
  nlinarith only [hc, hm]

theorem positive_subquadratic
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
    (hE0 : 0 < E) : E ^ 3 < 64 * M ^ 5 := by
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
  have hdl : h * l * t < d := by
    nlinarith only [hhsd, hhsld, mul_nonneg (by omega : 0 ≤ h) (by omega : 0 ≤ l)]
  have hmd : t * d ≤ M := by
    nlinarith only [hMeq, hl, hr, mul_nonneg (by omega : 0 ≤ t) (by omega : 0 ≤ h)]
  have hscale : h * l * t ^ 2 ≤ M := by
    have hm := mul_le_mul_of_nonneg_left hdl.le (show 0 ≤ t by omega)
    nlinarith only [hm, hmd]
  have hgrowth := positive_growth M h t l (by omega) hh ht hl (by omega) hscale
  have hEgrowth : E < 4 * (h * t) * M := by
    have hEc : E = (h * t + r + 1) * p - e := by
      rw [hEeq]
      nlinarith only [hMeq]
    have h1 : E < t * (h + 1) * p := by
      have hm := mul_le_mul_of_nonneg_right (show r + 1 ≤ t by omega) hp0.le
      nlinarith only [hm, hEc, he0]
    have h2 := mul_le_mul_of_nonneg_right (show h + 1 ≤ 2 * h by omega)
      (show 0 ≤ t * p by positivity)
    have h3 := mul_lt_mul_of_pos_right (show p < 2 * M by omega)
      (show 0 < 2 * h * t by positivity)
    nlinarith only [h1, h2, h3]
  exact cubic_finish M E h t (by omega) hE0.le
    (by nlinarith only [hgrowth, sq_nonneg M]) hEgrowth

theorem negative_subquadratic
    (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1))
    (hE0 : 0 < E) : E ^ 3 < 64 * M ^ 5 := by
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
  have hbase : t * d < 2 * M := by
    have hld : 2 * l < d := by omega
    have htd : d ≤ t * d := by
      nlinarith only [mul_nonneg (by omega : 0 ≤ t - 1) (by omega : 0 ≤ d)]
    nlinarith only [hMeq, hld, htd, hv,
      mul_nonneg (by omega : 0 ≤ t) (by omega : 0 ≤ h)]
  have hprod : (h * t) ^ 3 ≤ M ^ 2 := by
    by_cases ha : a ≤ 0
    · have hinner : t * h < l := by
        by_contra hn
        have hx : 0 ≤ t * h - l + v := by omega
        have hprod := mul_nonneg (show 0 ≤ l by omega) hx
        have hda := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ -a by omega)
        nlinarith only [heeq, hed, hprod, hda]
      have hhu' : h * u < d := by omega
      have hx := mul_lt_mul_of_pos_left hll (show 0 < h by omega)
      have hy := mul_lt_mul_of_pos_left hinner (show 0 < 2 * h by omega)
      have hdl : 2 * h ^ 2 * t < d := by nlinarith only [hhu', hx, hy]
      have hz := mul_lt_mul_of_pos_left hdl (show 0 < t by omega)
      have hsquare : (h * t) ^ 2 < M := by nlinarith only [hz, hbase]
      have hz1 : 1 ≤ h * t := by
        nlinarith only [hh, ht, mul_nonneg (by omega : 0 ≤ h - 1)
          (by omega : 0 ≤ t - 1)]
      have hzM : h * t ≤ M := by
        nlinarith only [hsquare,
          mul_nonneg (by omega : 0 ≤ h * t) (by omega : 0 ≤ h * t - 1)]
      have hc := mul_le_mul hsquare.le hzM (show 0 ≤ h * t by positivity)
        (show 0 ≤ M by omega)
      nlinarith only [hc, sq_nonneg M]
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
      have hht : h < t := by omega
      have hbase' : t * d < M := by
        have hx : 0 ≤ t * h := by positivity
        nlinarith only [hMeq, hhl, hx, hh]
      have hut : t < u := by
        have hx := mul_le_mul_of_nonneg_right (show 1 ≤ l by omega)
          (show 0 ≤ t + 1 by omega)
        dsimp [a] at ha1
        nlinarith only [hx, ha1]
      have hhu' : h * u < d := by omega
      have hx := mul_lt_mul_of_pos_left hut (show 0 < h by omega)
      have hdl : h * t < d := by omega
      have hy := mul_lt_mul_of_pos_left hdl (show 0 < t by omega)
      have hscale : h * t ^ 2 ≤ M := by nlinarith only [hy, hbase']
      have hz := pow_le_pow_left₀ (show 0 ≤ h * t ^ 2 by positivity) hscale 2
      have hw := mul_le_mul_of_nonneg_right hht.le
        (show 0 ≤ h ^ 2 * t ^ 3 by positivity)
      nlinarith only [hz, hw]
  have hEgrowth : E < 4 * (h * t) * M := by
    have hEc : E = (h * t + v + 1) * p - e := by
      rw [hEeq]
      nlinarith only [hMeq]
    have h1 : E < t * (h + 1) * p := by
      have hm := mul_le_mul_of_nonneg_right (show v + 1 ≤ t by omega) hp0.le
      nlinarith only [hm, hEc, he0]
    have h2 := mul_le_mul_of_nonneg_right (show h + 1 ≤ 2 * h by omega)
      (show 0 ≤ t * p by positivity)
    have h3 := mul_lt_mul_of_pos_right (show p < 2 * M by omega)
      (show 0 < 2 * h * t by positivity)
    nlinarith only [h1, h2, h3]
  exact cubic_finish M E h t (by omega) hE0.le hprod hEgrowth

/-- When the excess reaches the larger odd factor, its growth is subquadratic.
No primality, parity, or dyadic assumption is needed for this arithmetic result. -/
theorem block_free_subquadratic {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    E ^ 3 < 64 * M ^ 5 := by
  obtain ⟨o⟩ := general_orbit hM hd hdM hp hq hE hE0 hfree hEq
  by_cases hs : 0 ≤ o.s
  · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
    exact positive_subquadratic M d p q E o.h o.s o.e hM hd hdM hp hq hE
      o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_lt hslo
      o.q_congr o.e_congr hE0
  · have hs' : o.s ≤ 0 := by omega
    have hslo : 2 ≤ -o.s := by simpa only [abs_of_nonpos hs'] using o.abs_lower
    apply negative_subquadratic M d p q E o.h (-o.s) o.e hM hd hdM hp hq hE
      o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt
    · nlinarith only [o.end_pos]
    · exact hslo
    · simpa only [sub_eq_add_neg] using o.q_congr
    · have heq : o.e + d * (-o.s - 1) = -(d * (o.s + 1) - o.e) := by ring
      rw [heq]
      exact dvd_neg.mpr o.e_congr
    · exact hE0

/-- The full dichotomy: either an elementary gap-dependent bound holds,
or the excess satisfies the uniform subquadratic estimate. -/
theorem block_free_dichotomy {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) :
    (E < q ∧ (d + 1) * E < M * (M + d + 1)) ∨
      (q ≤ E ∧ E ^ 3 < 64 * M ^ 5) := by
  by_cases hEq : E < q
  · left
    refine ⟨hEq, ?_⟩
    have hx := mul_lt_mul_of_pos_left hEq (show 0 < d by omega)
    rw [hp] at hE
    nlinarith only [hx, hE]
  · right
    exact ⟨by omega, block_free_subquadratic hM hd hdM hp hq hE hE0 hfree (by omega)⟩

end WeirdAbundance.General

namespace WeirdAbundance.General

open Finset

/-- Structural dichotomy for actual weird numbers. The abundance is an integer
subtraction, and all hypotheses use Mathlib's original number-theoretic predicates. -/
theorem weird_abundance_dichotomy (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ E ^ 3 < 64 * M ^ 5) := by
  let m : ℕ := 2 ^ (k + 1) - 1
  let n : ℕ := 2 ^ k * p * q
  let e : ℕ := (∑ x ∈ n.divisors, x) - 2 * n
  let d : ℤ := (p : ℤ) - (m : ℤ)
  have hp2 : p ≠ 2 := by intro hh; obtain ⟨r, hr⟩ := hpodd; omega
  have hq2 : q ≠ 2 := by intro hh; obtain ⟨r, hr⟩ := hqodd; omega
  have hm : m + 1 = 2 ^ (k + 1) := by
    dsimp [m]
    have : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  have hhalf : m + 1 = 2 * 2 ^ k := by rw [hm, pow_succ]; ring
  have hfour : 4 ≤ 2 ^ (k + 1) := by
    calc
      4 = (2 : ℕ) ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm3 : 3 ≤ m := by omega
  have hM : (3 : ℤ) ≤ m := by exact_mod_cast hm3
  have hhalfZ : (m : ℤ) + 1 = 2 * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hhalf
  have hModd : Odd (m : ℤ) :=
    ⟨((2 ^ k : ℕ) : ℤ) - 1, by linarith only [hhalfZ]⟩
  have hps := weird_small_prime_lower hp hq hp2 hw
  obtain ⟨u, hu⟩ := hpodd
  have hpM : m + 2 ≤ p := by omega
  have hd : (2 : ℤ) ≤ d := by
    have hh : (m : ℤ) + 2 ≤ p := by exact_mod_cast hpM
    dsimp [d]
    omega
  have hpZ : (p : ℤ) = (m : ℤ) + d := by dsimp [d]; ring
  have hqZ : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hdeven : Even d := by
    obtain ⟨v, hv⟩ := hModd
    have huZ : (p : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
    exact ⟨(u : ℤ) - v, by dsimp [d]; linarith only [huZ, hv]⟩
  have hab : 2 * n < ∑ x ∈ n.divisors, x :=
    Nat.abundant_iff_sum_divisors.mp hw.1
  have hbalance : (∑ x ∈ n.divisors, x) = 2 * n + e := by dsimp [e]; omega
  have he0 : 0 < e := by dsimp [e]; omega
  have hepos : (0 : ℤ) < e := by exact_mod_cast he0
  have hsig : (∑ x ∈ n.divisors, x) = m * (p + 1) * (q + 1) :=
    sigma_two_prime_product hp hq hp2 hq2 hpq.ne
  have hdouble : (m + 1) * p * q = 2 * n := by
    rw [hhalf]
    dsimp [n]
    ring
  have hE : (e : ℤ) = (m : ℤ) * ((p : ℤ) + 1) - d * (q : ℤ) := by
    have htot : (m : ℤ) * ((p : ℤ) + 1) * ((q : ℤ) + 1) = 2 * (n : ℤ) + e := by
      exact_mod_cast (hsig.symm.trans hbalance)
    have htwo : ((m : ℤ) + 1) * p * q = 2 * (n : ℤ) := by exact_mod_cast hdouble
    dsimp [d]
    nlinarith only [htot, htwo]
  have hdM : d < (m : ℤ) := by
    by_contra hbad
    have h1 := mul_le_mul_of_nonneg_left (show (p : ℤ) + 1 ≤ q by omega)
      (show 0 ≤ d by omega)
    have h2 := mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ d by omega)
      (show 0 ≤ (p : ℤ) + 1 by positivity)
    nlinarith only [hE, hepos, h1, h2]
  have hfree : BlockFree (m : ℤ) p q e := by
    rintro ⟨a, b, c, ha0, ham, hb0, hbm, hc0, hcm, heq⟩
    have haeq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
    have hbeq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    have hceq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have ha' : a.toNat ≤ m := by exact_mod_cast (show (a.toNat : ℤ) ≤ m by omega)
    have hb' : b.toNat ≤ m := by exact_mod_cast (show (b.toNat : ℤ) ≤ m by omega)
    have hc' : c.toNat ≤ m := by exact_mod_cast (show (c.toNat : ℤ) ≤ m by omega)
    apply weird_three_blocks_free hp hq hp2 hq2 hpq.ne hw hbalance
    refine ⟨a.toNat, b.toNat, c.toNat, by omega, by omega, by omega, ?_⟩
    have heq' : (e : ℤ) = (a.toNat : ℤ) + (b.toNat : ℤ) * p + (c.toNat : ℤ) * q := by
      simpa only [haeq, hbeq, hceq] using heq
    exact_mod_cast heq'
  have hmZ : (m : ℤ) + 1 = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hm
  have heZ : (∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ) = (e : ℤ) := by
    have hh : (∑ x ∈ n.divisors, (x : ℤ)) = 2 * (n : ℤ) + e := by
      have hc : ((∑ x ∈ n.divisors, x : ℕ) : ℤ) = 2 * (n : ℤ) + e := by
        exact_mod_cast hbalance
      simpa only [Nat.cast_sum] using hc
    omega
  have hresult := block_free_dichotomy hM hd hdM hpZ hqZ hE hepos hfree
  dsimp only
  change (((∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ)) < q ∧
      ((p : ℤ) - ((2 : ℤ) ^ (k + 1) - 1) + 1) *
        ((∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ)) <
          ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) + 1)) ∨
    ((q : ℤ) ≤ ((∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ)) ∧
      ((∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ)) ^ 3 <
        64 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5)
  rw [heZ, show (2 : ℤ) ^ (k + 1) - 1 = (m : ℤ) by omega]
  have hdZ : (p : ℤ) - (m : ℤ) + 1 = d + 1 := by dsimp [d]
  rw [hdZ]
  simpa only [← hpZ] using hresult

/-- The subquadratic branch of the dichotomy, specialized to actual weird numbers. -/
theorem weird_abundance_subquadratic (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
      64 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  have h := weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw
  dsimp only at h
  rcases h with h | h
  · exact False.elim (not_lt_of_ge hEq h.1)
  · exact h.2

end WeirdAbundance.General

namespace WeirdAbundance.General

/-- The exponent 5/3 in the arithmetic theorem cannot be replaced by a smaller
exponent uniformly. This explicit block-free family has M of degree 3 and E of
degree 5 in t. It is an arithmetic example, not a family of weird numbers:
M is generally not one less than a power of two, and p,q need not be prime. -/
theorem sharp_family_block_free (t : ℤ) (ht : 2 ≤ t) :
    let M := t ^ 3 + t ^ 2 + t
    let p := M + t ^ 2 + 1
    let q := t * p + t + 1
    let E := t ^ 2 * p - 1
    BlockFree M p q E := by
  let M := t ^ 3 + t ^ 2 + t
  let p := M + t ^ 2 + 1
  let q := t * p + t + 1
  let E := t ^ 2 * p - 1
  change BlockFree M p q E
  have ht0 : 0 < t := by omega
  have hM0 : 0 < M := by dsimp [M]; positivity
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hEtq : E < t * q := by dsimp [E, q]; nlinarith only [sq_nonneg t, ht]
  rintro ⟨a, b, c, ha0, haM, hb0, _, hc0, _, hrepr⟩
  have hct : c < t := by
    by_contra hn
    have hx := mul_le_mul_of_nonneg_right (show t ≤ c by omega) hq0.le
    have hy := mul_nonneg hb0 hp0.le
    nlinarith only [hx, hy, hrepr, ha0, hEtq]
  have hdiv : p ∣ a + 1 + c * (t + 1) := by
    refine ⟨t ^ 2 - b - c * t, ?_⟩
    dsimp [E, q] at hrepr
    nlinarith only [hrepr]
  have hlo : 0 < a + 1 + c * (t + 1) := by positivity
  have hhi : a + 1 + c * (t + 1) < p := by
    have hx := mul_le_mul_of_nonneg_right (show c ≤ t - 1 by omega)
      (show 0 ≤ t + 1 by omega)
    dsimp [p]
    nlinarith only [haM, hx]
  have hz := small_dvd_zero hp0 (by omega) hhi hdiv
  omega

/-- The abundance identity for the sharpness family. -/
theorem sharp_family_identity (t : ℤ) :
    let M := t ^ 3 + t ^ 2 + t
    let d := t ^ 2 + 1
    let p := M + d
    let q := t * p + t + 1
    let E := t ^ 2 * p - 1
    E = M * (p + 1) - d * q := by dsimp only; ring

/-- Quantitative lower growth in the sharpness family. -/
theorem sharp_family_scale (t : ℤ) (ht : 2 ≤ t) :
    let M := t ^ 3 + t ^ 2 + t
    let p := M + t ^ 2 + 1
    let E := t ^ 2 * p - 1
    M ^ 5 ≤ 32 * E ^ 3 := by
  let M := t ^ 3 + t ^ 2 + t
  let p := M + t ^ 2 + 1
  let E := t ^ 2 * p - 1
  change M ^ 5 ≤ 32 * E ^ 3
  have ht0 : 0 ≤ t := by omega
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hMupper : M ≤ 2 * t ^ 3 := by
    dsimp [M]
    have hx := mul_nonneg (show 0 ≤ t - 2 by omega) (show 0 ≤ t ^ 2 by positivity)
    have hy := mul_nonneg ht0 (show 0 ≤ t - 1 by omega)
    nlinarith only [hx, hy]
  have hElower : t ^ 5 ≤ E := by
    dsimp [E, p, M]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht, sq_nonneg (t - 1)]
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have ht4 : 0 ≤ t ^ 4 := by positivity
    nlinarith only [ht2, ht3, ht4]
  have hx := pow_le_pow_left₀ hM0 hMupper 5
  have hy := pow_le_pow_left₀ (show 0 ≤ t ^ 5 by positivity) hElower 3
  nlinarith only [hx, hy]

end WeirdAbundance.General
