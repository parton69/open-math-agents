/-
A sharper abundance bound away from the Fermat-prime case.
Extension of Parton's Iannucci abundance bound, 30 November 2026.
The divisor/subset-sum bridge is imported from that work.
Apache-2.0.
-/
import IannucciBound
import Mathlib.NumberTheory.Fermat

namespace ImprovedAbundance
open WeirdAbundance
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def GoodModulus (M : ℤ) : Prop :=
  M ≠ 11 ∧ M ≠ 21 ∧ M ≠ 23 ∧ M ≠ 39 ∧ M ≠ 45 ∧ M ≠ 51 ∧ M ≠ 59

structure ArithmeticOrbit5 (M d p q E : ℤ) where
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
  abs_upper : |s| ≤ 14
  span : h * |s| ≤ d - 2
  d_bound : d < 9 * (h + 1)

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

/-- If the excess is smaller than the large prime, its elementary bound already
implies a strengthening of Iannucci's proposed upper bound. -/
lemma abundance_bound_of_lt_q5 {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 4 ≤ d) (hp : p = M + d) (hq : E < q)
    (hE : E = M * (p + 1) - d * q) : 5 * E < M * (M + 5) := by
  have hprod := mul_pos (show 0 < d by omega) (show 0 < q - E by omega)
  have hbase : (d + 1) * E < M * (M + d + 1) := by nlinarith
  by_contra h
  have hlarge : M * (M + 5) ≤ 5 * E := by omega
  have hmult := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ d + 1 by omega)
  have hsq := mul_nonneg (show 0 ≤ d - 4 by omega) (sq_nonneg M)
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

/-- A hypothetical violation of the abundance bound has a residue orbit confined
to one short interval, with a nonzero signed step of absolute value at most six. -/
lemma arithmetic_orbit5 {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 4 ≤ d) (hdM : d < M) (hdEven : Even d)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hlarge : M * (M + 5) ≤ 5 * E) :
    Nonempty (ArithmeticOrbit5 M d p q E) := by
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
    have hEq : E < q := by simpa [this] using hremq
    have := abundance_bound_of_lt_q5 hM hd hp hEq hE
    omega
  let rho : ℤ → ℤ := fun c => p - (E - c * q) % p
  have hrho_bounds : ∀ c : ℤ, 0 ≤ c → c ≤ h → 0 < rho c ∧ rho c < d := by
    intro c hc0 hch
    have hcE : c * q ≤ E := by
      have hmul := mul_le_mul_of_nonneg_right hch hq0.le
      nlinarith
    have hgap := residual_gap hM (by omega) hp hq hE hfree hc0 hcE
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
  have hdbound : d < 9 * (h + 1) := by
    have hMp : M * (p + 1) ≤ 2 * M * M := by
      have hmul := mul_le_mul_of_nonneg_left (show p + 1 ≤ 2 * M by omega)
        (show 0 ≤ M by omega)
      nlinarith
    have hM2 : M * M ≤ 5 * E := by nlinarith
    have hdq : d * q ≤ 9 * E := by nlinarith
    have heq : E < (h + 1) * q := by nlinarith
    have hmul : d * q < (9 * (h + 1)) * q := by nlinarith
    by_contra hn
    have hn' : 9 * (h + 1) ≤ d := by omega
    have hbad := mul_le_mul_of_nonneg_right hn' hq0.le
    omega
  have hsupper : |s| ≤ 14 := by
    by_cases hh : h = 1
    · obtain ⟨z, hz⟩ := hdEven
      have hd16 : d ≤ 16 := by omega
      simpa [hh] using (show h * |s| ≤ 14 by omega)
    · have hh2 : 2 ≤ h := by omega
      by_contra hn
      have hs15 : 15 ≤ |s| := by omega
      have hmul := mul_le_mul_of_nonneg_left hs15 hh0
      nlinarith
  exact ⟨⟨h, s, e, hh1, he0, hed, hend.1, hend.2, hqdiv, hediv,
    hEdiv, hrem0, hremq, hslow, hsupper, hspan, hdbound⟩⟩


set_option maxHeartbeats 100000000 in
theorem positive_finite_false5
    (M d h s t l r e : ℤ)
    (hModd : Odd M) (hMnot : GoodModulus M) (hdeven : Even d)
    (hd : 4 ≤ d) (hh : 1 ≤ h)
    (hslo : 2 ≤ s) (hshi : s ≤ 14)
    (ht : 1 ≤ t) (hl : 1 ≤ l) (hr : 0 ≤ r) (hrt : r < t)
    (hld : l * (t + 1) ≤ s) (hhl : h < l + r)
    (hdb : d < 9 * (h + 1))
    (hMeq : M = t * (d + h) + l + r)
    (heeq : e = d * (s + 1) - l * (M + d))
    (he : 0 < e) (hend : e + h * s < d)
    (hlarge : M * (M + 5) ≤ 5 * ((M + 1 - d * t - l) * (M + d) - e)) : False := by
  have ht13 : t ≤ 13 := by
    nlinarith only [hld, hshi,
      mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t + 1)]
  have hl7 : l ≤ 7 := by
    nlinarith only [hld, hshi,
      mul_nonneg (by omega : 0 ≤ l) (by omega : 0 ≤ t - 1)]
  have hlt14 : l + t ≤ 14 := by
    nlinarith only [hld, hshi,
      mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t)]
  have hh12 : h ≤ 12 := by omega
  have hr12 : r ≤ 12 := by omega
  have hd116 : d ≤ 116 := by omega
  rcases hMnot with ⟨h11, h21, h23, h39, h45, h51, h59⟩
  rcases hModd with ⟨m, hm⟩
  rcases hdeven with ⟨z, hz⟩
  subst M e
  interval_cases t <;> interval_cases l <;> norm_num at * <;> try omega
  all_goals interval_cases s <;> norm_num at * <;> try omega
  all_goals interval_cases r <;> norm_num at * <;> try omega
  all_goals interval_cases h <;> norm_num at * <;> try omega
  all_goals interval_cases d <;> norm_num at *
  all_goals omega

set_option maxHeartbeats 100000000 in
theorem positive_small_step_false5
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M) (hModd : Odd M) (hMnot : GoodModulus M)
    (hd : 4 ≤ d) (hdeven : Even d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d)
    (hend : e + h * s < d)
    (hslo : 2 ≤ s) (hshi : s ≤ 14)
    (hqmod : p ∣ q - s) (hemod : p ∣ d * (s + 1) - e)
    (hdb : d < 9 * (h + 1)) (hlarge : M * (M + 5) ≤ 5 * E) : False := by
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
  have heeq' : e = d * (s + 1) - l * (M + d) := by rw [← hp]; nlinarith only [heq]
  rw [hEeq, hp] at hlarge
  exact positive_finite_false5 M d h s t l r e hModd hMnot hdeven hd hh hslo hshi
    ht hl hr hrt hld hhl hdb hMeq heeq' he0 hend hlarge


set_option maxHeartbeats 100000000 in
theorem negative_finite_false5
    (M d h u t l v e : ℤ)
    (hModd : Odd M) (hdeven : Even d)
    (hd : 4 ≤ d) (hh : 1 ≤ h) (hh12 : h ≤ 12)
    (hulo : 2 ≤ u) (huhi : u ≤ 14)
    (ht : 2 ≤ t) (ht13 : t ≤ 13) (hl : 1 ≤ l) (hl6 : l ≤ 6)
    (hv : 0 ≤ v) (hvt : v < t) (hll : 2*l < u)
    (hdb : d < 9 * (h + 1))
    (hMeq : M = t * (d + h) - l + v)
    (heeq : e = l * (M + d) - d * (u - 1))
    (he : 0 < e) (hed : e < d) (hend : 0 < e - h * u)
    (hlarge : M * (M + 5) ≤ 5 * ((M - d * t + 1 + l) * (M + d) - e)) : False := by
  have hv12 : v ≤ 12 := by omega
  have hd116 : d ≤ 116 := by omega
  rcases hModd with ⟨m, hm⟩
  rcases hdeven with ⟨z, hz⟩
  subst M e
  interval_cases t <;> interval_cases l <;> norm_num at * <;> try omega
  all_goals interval_cases u <;> norm_num at * <;> try omega
  all_goals interval_cases v <;> norm_num at * <;> try omega
  all_goals interval_cases h <;> norm_num at * <;> try omega
  all_goals interval_cases d <;> norm_num at *
  all_goals omega

set_option maxHeartbeats 2000000 in
theorem negative_small_step_false5
    (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hModd : Odd M) (hdeven : Even d) (hd : 4 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u) (huhi : u ≤ 14)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1))
    (hdb : d < 9 * (h + 1)) (hlarge : M * (M + 5) ≤ 5 * E) : False := by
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
  have hlp : l * p < d * u := by nlinarith only [heq, hed]
  have htwo : 2 * d < p := by omega
  have hll : 2 * l < u := by
    by_contra hn
    have hmul : d * u ≤ d * (2 * l) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hmul' : 2 * d * l < p * l := mul_lt_mul_of_pos_right htwo (by omega)
    nlinarith only [hmul, hmul', hlp]
  have hl6 : l ≤ 6 := by omega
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
  have ha_if (hinner : 0 ≤ t * h - l + v) : 1 ≤ a := by
    by_contra hn
    have hda : d ≤ d * (1 - a) := by
      have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ 1 - a) (by omega : 0 ≤ d)
      simpa using this
    nlinarith only [heeq, hed, hda, mul_nonneg (by omega : 0 ≤ l) hinner]
  have th_ge_t : t ≤ t*h := by
    nlinarith only [mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ h-1 by omega)]
  have th_ge_h : h ≤ t*h := by
    nlinarith only [mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ h by omega)]
  have ht13 : t ≤ 13 := by
    by_contra bad
    have ha := ha_if (by omega)
    have lower := mul_nonneg (show 0 ≤ l-1 by omega) (show 0 ≤ t+1 by omega)
    dsimp [a] at ha
    nlinarith only [ha, lower, huhi, bad]
  have hfinal : e - h * u = d * (1 - a) - h * (l + a) + l * (v - l) := by
    dsimp [a] at heeq ⊢
    nlinarith only [heeq]
  have hh12 : h ≤ 12 := by
    by_contra bad
    have ha := ha_if (by omega)
    have hx : d * (1-a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hy : h*l ≤ h*(l+a) := by
      nlinarith only [mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ a by omega)]
    have hz : l*(v-l) ≤ l*h := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith only [hfinal, hx, hy, hz, hend0]
  have heeq' : e = l * (M + d) - d * (u - 1) := by rw [← hp]; exact heq
  rw [hEeq, hp] at hlarge
  exact negative_finite_false5 M d h u t l v e hModd hdeven hd hh hh12 hulo huhi
    ht ht13 hl hl6 hv hvt hll hdb hMeq heeq' he0 hed hend0 hlarge

set_option maxHeartbeats 8000000 in
theorem small_steps_false5
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M) (hModd : Odd M) (hMnot : GoodModulus M)
    (hd : 4 ≤ d) (hdeven : Even d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d)
    (hend0 : 0 < e + h * s) (hend : e + h * s < d)
    (hslo : 2 ≤ |s|) (hshi : |s| ≤ 14)
    (hqmod : p ∣ q - s) (hemod : p ∣ d * (s + 1) - e)
    (hdb : d < 9 * (h + 1)) (hlarge : M * (M + 5) ≤ 5 * E) : False := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs] at hslo hshi
    exact positive_small_step_false5 M d p q E h s e hM hModd hMnot hd hdeven hdM hp
      hqp hE hh hrem0 hremq he0 hed hend hslo hshi hqmod hemod hdb hlarge
  · have hs' : s ≤ 0 := by omega
    rw [abs_of_nonpos hs'] at hslo hshi
    apply negative_small_step_false5 M d p q E h (-s) e hM hModd hdeven hd hdM hp hqp hE hh
      hrem0 hremq he0 hed
    · nlinarith [hend0]
    · exact hslo
    · exact hshi
    · simpa only [sub_eq_add_neg] using hqmod
    · have heq : e + d * (-s - 1) = -(d * (s + 1) - e) := by ring
      rw [heq]
      exact dvd_neg.mpr hemod

    · exact hdb
    · exact hlarge

/-- The stronger arithmetic bound holds outside seven small exceptional moduli. -/
theorem block_free_five_bound {M d p q E : ℤ}
    (hM : 3 ≤ M) (hModd : Odd M) (hMnot : GoodModulus M)
    (hd : 4 ≤ d) (hdEven : Even d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) :
    5 * E < M * (M + 5) := by
  by_contra hn
  have hlarge : M * (M + 5) ≤ 5 * E := by omega
  obtain ⟨o⟩ := arithmetic_orbit5 hM hd hdM hdEven hp hq hE hE0 hfree hlarge
  exact small_steps_false5 M d p q E o.h o.s o.e hM hModd hMnot hd hdEven hdM hp hq hE
    o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_pos o.end_lt
    o.abs_lower o.abs_upper o.q_congr o.e_congr o.d_bound hlarge

lemma good_modulus_two_pow_sub_one (r : ℕ) :
    GoodModulus ((2 : ℤ)^r - 1) := by
  by_cases hr : r ≤ 5
  · interval_cases r <;> norm_num [GoodModulus]
  · have hn : 64 ≤ (2 : ℕ)^r := by
      calc
        64 = (2 : ℕ)^6 := by norm_num
        _ ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : (64 : ℤ) ≤ (2 : ℤ)^r := by exact_mod_cast hn
    dsimp [GoodModulus]
    omega

open Finset

/-- Except when the smaller odd prime is `2^(k+1)+1`, the abundance has
quadratic coefficient at most one fifth, improving the one-third bound. -/
theorem weird_abundance_nonfermat (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hnotfermat : p ≠ 2 ^ (k + 1) + 1) :
    5 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
      ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) + 4) := by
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
  have hd4 : (4 : ℤ) ≤ d := by
    have hdne : d ≠ 2 := by
      intro hd2
      apply hnotfermat
      have heq : (p : ℤ) = (m : ℤ) + 2 := by omega
      have heqN : p = m + 2 := by exact_mod_cast heq
      omega
    obtain ⟨v, hv⟩ := hdeven
    omega
  have hmZ : (m : ℤ) + 1 = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hm
  have hMnot : GoodModulus (m : ℤ) := by
    have heq : (m : ℤ) = (2 : ℤ)^(k+1)-1 := by omega
    rw [heq]
    exact good_modulus_two_pow_sub_one (k+1)
  have hresult := block_free_five_bound hM hModd hMnot hd4 hdeven hdM hpZ hqZ hE hepos hfree
  have heZ : (∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ) = (e : ℤ) := by
    have hh : (∑ x ∈ n.divisors, (x : ℤ)) = 2 * (n : ℤ) + e := by
      have hc : ((∑ x ∈ n.divisors, x : ℕ) : ℤ) = 2 * (n : ℤ) + e := by
        exact_mod_cast hbalance
      simpa only [Nat.cast_sum] using hc
    omega
  change 5 * ((∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ)) < _
  rw [heZ]
  calc
    5 * (e : ℤ) < (m : ℤ) * ((m : ℤ) + 5) := hresult
    _ = ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) + 4) := by
      rw [show (2 : ℤ)^(k+1) = (m : ℤ)+1 by omega]
      ring


/-- In particular, the improved bound holds unless `k+1` is a power of two. -/
theorem weird_abundance_non_power_two_exponent (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hexponent : ¬ ∃ r : ℕ, k + 1 = 2^r) :
    5 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
      ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ (k + 1) + 4) := by
  apply weird_abundance_nonfermat k p q hk hp hq hpodd hqodd hpq hw
  intro eq
  apply hexponent
  exact Nat.pow_of_pow_add_prime (by decide) (by omega) (eq ▸ hp)

end ImprovedAbundance
