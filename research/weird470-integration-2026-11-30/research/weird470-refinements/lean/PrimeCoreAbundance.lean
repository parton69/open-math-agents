/-
Unit cubic abundance bounds from the arithmetic structure of the core M.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
Every cubic conclusion retains the high-excess hypothesis E >= q.
-/
import OptimalAbundance

namespace WeirdAbundance.PrimeCore

set_option maxHeartbeats 2000000

/-- Transfer a strict unit cubic/fifth bound through a non-strict ratio comparison. -/
lemma transfer_unit_lt {M E m e : ℤ} (hM : 0 < M) (hm : 0 < m)
    (hcross : E ^ 3 * m ^ 5 ≤ e ^ 3 * M ^ 5) (hbound : e ^ 3 < m ^ 5) :
    E ^ 3 < M ^ 5 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m ^ 5 by positivity)
  calc
    E ^ 3 * m ^ 5 ≤ e ^ 3 * M ^ 5 := hcross
    _ < m ^ 5 * M ^ 5 := mul_lt_mul_of_pos_right hbound (by positivity)
    _ = M ^ 5 * m ^ 5 := mul_comm _ _

/-- The endpoint B=t²-t is strictly below the unit cubic scale. -/
lemma endpoint_unit_lt (t : ℤ) (ht : 2 ≤ t) :
    ((t + 2) * (t ^ 2 - t) ^ 2 + (t + 1) * (t ^ 2 - t) - 1) ^ 3 <
      ((t + 1) * (t ^ 2 - t) + t) ^ 5 := by
  have ht0 : 0 < t := by omega
  have ht1 : 0 < t - 1 := by omega
  have hC : 0 < t ^ 2 - t := by nlinarith only [mul_pos ht0 ht1]
  have hprod : 0 < (t + 1) * (t ^ 2 - t) := by positivity
  have hF0 : 0 ≤ (t + 2) * (t ^ 2 - t) ^ 2 + (t + 1) * (t ^ 2 - t) - 1 := by
    have hsq : 0 ≤ (t + 2) * (t ^ 2 - t) ^ 2 := by positivity
    omega
  have hgap : 0 < 2 * t ^ 2 * (t - 1) + t + 1 := by positivity
  have hF : (t + 2) * (t ^ 2 - t) ^ 2 + (t + 1) * (t ^ 2 - t) - 1 < t ^ 5 := by
    nlinarith only [hgap]
  have hmass : (t + 1) * (t ^ 2 - t) + t = t ^ 3 := by ring
  rw [hmass]
  have hc := pow_lt_pow_left₀ hF hF0 (by decide : (3 : ℕ) ≠ 0)
  simpa only [← pow_mul] using hc

/-- A supercritical positive orbit forces a nontrivial divisor close to the cube root. -/
theorem positive_supercritical_witness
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
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 := by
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
      refine ⟨t, ht2, htM, ⟨d + t, hMmul⟩, hmass, ?_⟩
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
theorem supercritical_has_near_cube_divisor {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hsuper : M ^ 5 ≤ E ^ 3) :
    ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 := by
  obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hE0 hfree hEq
  by_cases hs : 0 ≤ o.s
  · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
    exact positive_supercritical_witness M d p q E o.h o.s o.e hM hd hdM hp hq hE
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

/-- Absence of the required near-cube divisor yields the strict unit bound. -/
theorem block_free_unit_of_no_near_cube_divisor {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (hno : ¬ ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3) : E ^ 3 < M ^ 5 := by
  by_contra hn
  exact hno (supercritical_has_near_cube_divisor hM hd hdM hp hq hE hE0 hfree hEq
    (le_of_not_gt hn))

/-- The interval's upper endpoint is always below twice the cube of t. -/
lemma near_cube_lt_two_cubes (M t : ℤ) (hM : 0 ≤ M) (ht : 2 ≤ t)
    (hupper : M ^ 2 < (t * (t + 1)) ^ 3) : M < 2 * t ^ 3 := by
  have ht0 : 0 < t := by omega
  have hu : 0 ≤ t - 2 := by omega
  have hpoly : 0 < 3 * (t - 2) ^ 3 + 15 * (t - 2) ^ 2 + 21 * (t - 2) + 5 := by
    positivity
  have hsmall : (t + 1) ^ 3 < 4 * t ^ 3 := by nlinarith only [hpoly]
  have hm := mul_lt_mul_of_pos_left hsmall (show 0 < t ^ 3 by positivity)
  have hsq : M ^ 2 < (2 * t ^ 3) ^ 2 := by nlinarith only [hupper, hm]
  by_contra hn
  have hpow := pow_le_pow_left₀ (show 0 ≤ 2 * t ^ 3 by positivity)
    (le_of_not_gt hn) 2
  exact (not_lt_of_ge hpow) hsq

/-- A prime core has no nontrivial divisor satisfying the obstruction. -/
lemma prime_core_no_near_cube_divisor (M : ℤ) (hM : 0 ≤ M) (hprime : M.natAbs.Prime) :
    ¬ ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 := by
  rintro ⟨t, ht, htM, hdiv, _, _⟩
  have ht0 : 0 ≤ t := by omega
  have hdvd : t.natAbs ∣ M.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Int.natAbs_of_nonneg ht0, Int.natAbs_of_nonneg hM] using hdiv
  rcases hprime.eq_one_or_self_of_dvd t.natAbs hdvd with h1 | hself
  · have hc := congrArg (fun n : ℕ => (n : ℤ)) h1
    simp only [Int.natAbs_of_nonneg ht0, Nat.cast_one] at hc
    omega
  · have hc := congrArg (fun n : ℕ => (n : ℤ)) hself
    simp only [Int.natAbs_of_nonneg ht0, Int.natAbs_of_nonneg hM] at hc
    omega

/-- A core one less than a cube cannot have the required near-cube divisor. -/
lemma cube_minus_one_no_near_cube_divisor (M x : ℤ) (hx : 2 ≤ x) (hcore : M = x ^ 3 - 1) :
    ¬ ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 := by
  rintro ⟨t, ht, _, _, hlower, hupper⟩
  have ht0 : 0 ≤ t := by omega
  have hx0 : 0 ≤ x := by omega
  have htx : t ≤ x - 1 := by
    by_contra hn
    have hp := pow_le_pow_left₀ hx0 (show x ≤ t by omega) 3
    have hnonneg : 0 ≤ t ^ 2 + t := by positivity
    nlinarith only [hp, hlower, hcore, hnonneg]
  have hm := mul_le_mul htx (show t + 1 ≤ x by omega)
    (show 0 ≤ t + 1 by omega) (show 0 ≤ x - 1 by omega)
  have hm' : t * (t + 1) ≤ x * (x - 1) := by nlinarith only [hm]
  have hc := pow_le_pow_left₀ (show 0 ≤ t * (t + 1) by positivity) hm' 3
  have hbound : M ^ 2 < (x * (x - 1)) ^ 3 := hupper.trans_le hc
  have hshift : 0 ≤ x - 2 := by omega
  have hpoly : 0 < 3 * (x - 2) ^ 2 + 9 * (x - 2) + 5 := by positivity
  have hcoeff : 0 < 3 * x ^ 2 - 3 * x - 1 := by nlinarith only [hpoly]
  have hgap : 0 < x ^ 3 * (3 * x ^ 2 - 3 * x - 1) + 1 := by positivity
  have hid : M ^ 2 - (x * (x - 1)) ^ 3 =
      x ^ 3 * (3 * x ^ 2 - 3 * x - 1) + 1 := by rw [hcore]; ring
  linarith only [hbound, hgap, hid]

/-- Every prime power core is also excluded by the near-cube divisor interval. -/
lemma prime_power_core_no_near_cube_divisor (M : ℤ) (P a : ℕ) (hM : 0 ≤ M)
    (hP : P.Prime) (hcore : M = (P : ℤ) ^ a) :
    ¬ ∃ t : ℤ, 2 ≤ t ∧ t < M ∧ t ∣ M ∧
      t ^ 3 + t ^ 2 + t ≤ M ∧ M ^ 2 < (t * (t + 1)) ^ 3 := by
  rintro ⟨t, ht, _, hdiv, hlower, hupper⟩
  have ht0 : 0 ≤ t := by omega
  have hP2 : (2 : ℤ) ≤ P := by exact_mod_cast hP.two_le
  have hP1 : (1 : ℤ) ≤ P := by omega
  have hdvd : t.natAbs ∣ P ^ a := by
    apply Int.dvd_natCast.mp
    simpa only [Nat.cast_pow] using (hcore ▸ hdiv)
  obtain ⟨b, _, htb⟩ := (Nat.dvd_prime_pow hP).mp hdvd
  have htbase : t = (P : ℤ) ^ b := by
    calc
      t = (t.natAbs : ℤ) := (Int.natAbs_of_nonneg ht0).symm
      _ = ((P ^ b : ℕ) : ℤ) := by rw [htb]
      _ = (P : ℤ) ^ b := by simp only [Nat.cast_pow]
  have hlow : t ^ 3 < M := by nlinarith only [hlower, ht, sq_nonneg t]
  have hupp : M < 2 * t ^ 3 := near_cube_lt_two_cubes M t hM ht hupper
  have hab : b * 3 < a := by
    by_contra hn
    have hp := pow_le_pow_right₀ hP1 (show a ≤ b * 3 by omega)
    have hcube : (P : ℤ) ^ (b * 3) = t ^ 3 := by rw [pow_mul, ← htbase]
    rw [← hcore, hcube] at hp
    exact (not_le_of_gt hlow) hp
  have hpow := pow_le_pow_right₀ hP1 (show b * 3 + 1 ≤ a by omega)
  rw [pow_succ, pow_mul, ← htbase, ← hcore] at hpow
  have hmul := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ t ^ 3 by positivity)
  nlinarith only [hpow, hmul, hupp]

/-- The high-excess block-free model has unit cubic constant for prime cores. -/
theorem block_free_prime_core {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hprime : M.natAbs.Prime) :
    E ^ 3 < M ^ 5 :=
  block_free_unit_of_no_near_cube_divisor hM hd hdM hp hq hE hE0 hfree hEq
    (prime_core_no_near_cube_divisor M (by linarith only [hM]) hprime)

/-- The high-excess block-free model has unit cubic constant for cube-minus-one cores. -/
theorem block_free_cube_minus_one {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (x : ℤ) (hx : 2 ≤ x) (hcore : M = x ^ 3 - 1) : E ^ 3 < M ^ 5 :=
  block_free_unit_of_no_near_cube_divisor hM hd hdM hp hq hE hE0 hfree hEq
    (cube_minus_one_no_near_cube_divisor M x hx hcore)

/-- The high-excess block-free model has unit cubic constant for prime-power cores. -/
theorem block_free_prime_power_core {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E)
    (P a : ℕ) (hP : P.Prime) (hcore : M = (P : ℤ) ^ a) : E ^ 3 < M ^ 5 :=
  block_free_unit_of_no_near_cube_divisor hM hd hdM hp hq hE hE0 hfree hEq
    (prime_power_core_no_near_cube_divisor M P a (by linarith only [hM]) hP hcore)

open Finset

/-- A Mersenne-prime core gives the strict unit cubic bound for actual weird
prime tuples in the high-excess regime. -/
theorem weird_mersenne_prime_core (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) (hprime : (2 ^ (k + 1) - 1).Prime) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 < ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  let m : ℕ := 2 ^ (k + 1) - 1
  have hm : m + 1 = 2 ^ (k + 1) := by
    dsimp [m]
    have hpow : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  have hmZ : (m : ℤ) + 1 = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hm
  have hmAs : (m : ℤ) = M := by dsimp [M]; linarith only [hmZ]
  have hprime' : M.natAbs.Prime := by
    rw [← hmAs]
    simpa only [Int.natAbs_natCast] using hprime
  exact block_free_prime_core hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree hEq hprime'

/-- Exponents divisible by three give cube-minus-one cores, hence the strict
unit cubic bound for actual weird prime tuples whenever E reaches q. -/
theorem weird_exponent_multiple_three (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) (hthree : 3 ∣ k + 1) :
    ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 < ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
    2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  obtain ⟨a, ha⟩ := hthree
  have ha1 : 1 ≤ a := by omega
  let x : ℤ := 2 ^ a
  have hx : 2 ≤ x := by
    dsimp [x]
    calc
      (2 : ℤ) = 2 ^ (1 : ℕ) := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha1
  have hcore : M = x ^ 3 - 1 := by
    dsimp [M, x]
    rw [ha, Nat.mul_comm 3 a, pow_mul]
  exact block_free_cube_minus_one hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree hEq x hx hcore

end WeirdAbundance.PrimeCore
