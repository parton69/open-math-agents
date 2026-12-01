/-
A proof of Iannucci's abundance bound for weird numbers 2^k p q.
Prepared for Maurizio Parton (@parton69) with ChatGPT (GPT-6 Astra Pro), 2026-11-30.
Source conjecture: D. E. Iannucci, arXiv:1504.02761, Section 3, equation (6).
The elementary divisor-block setup is credited to Iannucci.
The sigma helper lemmas also occur in the Left to Solve proof by @ivillar.
Released under the Apache License 2.0, matching Mathlib and open-math-agents.
-/

import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum

/-!
Integer residue orbits for the abundance bound of Iannucci.
The next section handles the resulting finite small-step cases.
-/

namespace WeirdAbundance

set_option maxHeartbeats 2000000

def BlockFree (M p q E : ℤ) : Prop :=
  ¬ ∃ a b c : ℤ, 0 ≤ a ∧ a ≤ M ∧ 0 ≤ b ∧ b ≤ M ∧ 0 ≤ c ∧ c ≤ M ∧
    E = a + b * p + c * q

structure ArithmeticOrbit (M d p q E : ℤ) where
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
  abs_upper : |s| ≤ 6
  span : h * |s| ≤ d - 2
  d_bound : d < 5 * (h + 1)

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
lemma abundance_bound_of_lt_q {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hp : p = M + d) (hq : E < q)
    (hE : E = M * (p + 1) - d * q) : 3 * E < M * (M + 3) := by
  have hprod := mul_pos (show 0 < d by omega) (show 0 < q - E by omega)
  have hbase : (d + 1) * E < M * (M + d + 1) := by nlinarith
  by_contra h
  have hlarge : M * (M + 3) ≤ 3 * E := by omega
  have hmult := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ d + 1 by omega)
  have hsq := mul_nonneg (show 0 ≤ d - 2 by omega) (sq_nonneg M)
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
lemma arithmetic_orbit {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M) (hdEven : Even d)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hlarge : M * (M + 3) ≤ 3 * E) :
    Nonempty (ArithmeticOrbit M d p q E) := by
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
    have := abundance_bound_of_lt_q hM hd hp hEq hE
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
  have hdbound : d < 5 * (h + 1) := by
    have hMp : M * (p + 1) ≤ 2 * M * M := by
      have hmul := mul_le_mul_of_nonneg_left (show p + 1 ≤ 2 * M by omega)
        (show 0 ≤ M by omega)
      nlinarith
    have hM2 : M * M ≤ 3 * E := by nlinarith
    have hdq : d * q ≤ 5 * E := by nlinarith
    have heq : E < (h + 1) * q := by nlinarith
    have hmul : d * q < (5 * (h + 1)) * q := by nlinarith
    by_contra hn
    have hn' : 5 * (h + 1) ≤ d := by omega
    have hbad := mul_le_mul_of_nonneg_right hn' hq0.le
    omega
  have hsupper : |s| ≤ 6 := by
    by_cases hh : h = 1
    · obtain ⟨z, hz⟩ := hdEven
      have hd8 : d ≤ 8 := by omega
      simpa [hh] using (show h * |s| ≤ 6 by omega)
    · have hh2 : 2 ≤ h := by omega
      by_contra hn
      have hs7 : 7 ≤ |s| := by omega
      have hmul := mul_le_mul_of_nonneg_left hs7 hh0
      nlinarith
  exact ⟨⟨h, s, e, hh1, he0, hed, hend.1, hend.2, hqdiv, hediv,
    hEdiv, hrem0, hremq, hslow, hsupper, hspan, hdbound⟩⟩

end WeirdAbundance

namespace WeirdAbundance

/- These arithmetic lemmas use integer variables throughout.  The modulus is
   p = M+d, and e is the distance of the residue of E from the right endpoint p.
   All finite cases below are proved by ordinary kernel-checked Lean tactics. -/

set_option maxHeartbeats 8000000 in
theorem positive_finite_false
    (M d h s t l r e : ℤ)
    (hModd : Odd M) (hdeven : Even d)
    (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hslo : 2 ≤ s) (hshi : s ≤ 6)
    (ht : 1 ≤ t) (hl : 1 ≤ l) (hr : 0 ≤ r) (hrt : r < t)
    (hld : l * (t + 1) ≤ s) (hhl : h < l + r)
    (hdb : d < 5 * (h + 1))
    (hMeq : M = t * (d + h) + l + r)
    (heeq : e = d * (s + 1) - l * (M + d))
    (he : 0 < e) (hend : e + h * s < d)
    (hlarge : M * M ≤ 3 * ((M + 1 - d * t - l) * (M + d) - e)) : False := by
  have ht5 : t ≤ 5 := by
    nlinarith only [hld, hshi,
      mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t + 1)]
  have hl3 : l ≤ 3 := by
    nlinarith only [hld, hshi,
      mul_nonneg (by omega : 0 ≤ l) (by omega : 0 ≤ t - 1)]
  have hlt6 : l + t ≤ 6 := by
    nlinarith only [hld, hshi,
      mul_nonneg (by omega : 0 ≤ l - 1) (by omega : 0 ≤ t)]
  have hh4 : h ≤ 4 := by omega
  have hr4 : r ≤ 4 := by omega
  have hd24 : d ≤ 24 := by omega
  rcases hModd with ⟨m, hm⟩
  rcases hdeven with ⟨z, hz⟩
  subst M e
  interval_cases t <;> interval_cases l <;> norm_num at * <;> try omega
  all_goals interval_cases s <;> norm_num at * <;> try omega
  all_goals interval_cases r <;> norm_num at * <;> try omega
  all_goals interval_cases h <;> norm_num at * <;> try omega
  all_goals interval_cases d <;> norm_num at *

set_option maxHeartbeats 8000000 in
theorem positive_small_step_false
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M) (hModd : Odd M)
    (hd : 2 ≤ d) (hdeven : Even d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d)
    (hend : e + h * s < d)
    (hslo : 2 ≤ s) (hshi : s ≤ 6)
    (hqmod : p ∣ q - s) (hemod : p ∣ d * (s + 1) - e)
    (hdb : d < 5 * (h + 1)) (hlarge : M * M ≤ 3 * E) : False := by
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
  exact positive_finite_false M d h s t l r e hModd hdeven hd hh hslo hshi
    ht hl hr hrt hld hhl hdb hMeq heeq' he0 hend hlarge

set_option maxHeartbeats 2000000 in
theorem negative_small_step_false
    (M d p q E h u e : ℤ)
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d) (hend0 : 0 < e - h * u)
    (hulo : 2 ≤ u) (huhi : u ≤ 6)
    (hqmod : p ∣ q + u) (hemod : p ∣ e + d * (u - 1)) : False := by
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
  have hl2 : l ≤ 2 := by
    have hlp : l * p < d * u := by nlinarith only [heq, hed]
    have htwo : 2 * d < p := by omega
    have hll : 2 * l < u := by
      by_contra hn
      have hmul : d * u ≤ d * (2 * l) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hmul' : 2 * d * l < p * l := mul_lt_mul_of_pos_right htwo (by omega)
      nlinarith only [hmul, hmul', hlp]
    omega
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
  have hinner : 0 ≤ t * h - l + v := by
    nlinarith only [ht, hh, hl2, hv,
      mul_nonneg (by omega : 0 ≤ t - 2) (by omega : 0 ≤ h - 1)]
  have ha : 1 ≤ a := by
    by_contra hn
    have hda : d ≤ d * (1 - a) := by
      have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ 1 - a) (by omega : 0 ≤ d)
      simpa using this
    nlinarith only [heeq, hed, hda, mul_nonneg (by omega : 0 ≤ l) hinner]
  have hbound : l * (t + 1) ≤ 5 := by dsimp [a] at ha; omega
  have hl1 : l = 1 := by
    have hlt : 3 * l ≤ l * (t + 1) := by
      have := mul_le_mul_of_nonneg_left (by omega : 3 ≤ t + 1) (by omega : 0 ≤ l)
      nlinarith only [this]
    omega
  have ht4 : t ≤ 4 := by rw [hl1] at hbound; omega
  have hfinal : e - h * u = d * (1 - a) - h * (l + a) + l * (v - l) := by
    dsimp [a] at heeq ⊢
    nlinarith only [heeq]
  have hx : d * (1 - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hy : 2 ≤ h * (l + a) := by
    rw [hl1]
    nlinarith only [ha, mul_nonneg (by omega : 0 ≤ h - 1) (by omega : 0 ≤ a + 1)]
  rw [hl1] at hfinal hy
  nlinarith only [hfinal, hx, hy, ht4, hvt, hend0]

set_option maxHeartbeats 8000000 in
theorem small_steps_false
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M) (hModd : Odd M)
    (hd : 2 ≤ d) (hdeven : Even d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d)
    (hend0 : 0 < e + h * s) (hend : e + h * s < d)
    (hslo : 2 ≤ |s|) (hshi : |s| ≤ 6)
    (hqmod : p ∣ q - s) (hemod : p ∣ d * (s + 1) - e)
    (hdb : d < 5 * (h + 1)) (hlarge : M * M ≤ 3 * E) : False := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs] at hslo hshi
    exact positive_small_step_false M d p q E h s e hM hModd hd hdeven hdM hp
      hqp hE hh hrem0 hremq he0 hed hend hslo hshi hqmod hemod hdb hlarge
  · have hs' : s ≤ 0 := by omega
    rw [abs_of_nonpos hs'] at hslo hshi
    apply negative_small_step_false M d p q E h (-s) e hM hd hdM hp hqp hE hh
      hrem0 hremq he0 hed
    · nlinarith [hend0]
    · exact hslo
    · exact hshi
    · simpa only [sub_eq_add_neg] using hqmod
    · have heq : e + d * (-s - 1) = -(d * (s + 1) - e) := by ring
      rw [heq]
      exact dvd_neg.mpr hemod

end WeirdAbundance

/-!
The integer arithmetic core of the abundance bound conjectured in
Douglas E. Iannucci, "On primitive weird numbers of the form 2^k p q"
(2015), Section 3, equation (6), https://arxiv.org/abs/1504.02761.

This module makes no assertion about priority. The separate number-theoretic
bridge derives its hypotheses from an actual weird number.
-/

namespace WeirdAbundance

/-- A missing sum of three bounded coefficient blocks constrains the excess.
The modulus parameter is any odd integer, not necessarily one less than a power
of two. No primality hypothesis is needed for this arithmetic statement. -/
theorem block_free_abundance_bound {M d p q E : ℤ}
    (hM : 3 ≤ M) (hModd : Odd M)
    (hd : 2 ≤ d) (hdEven : Even d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) :
    3 * E < M * (M + 3) := by
  by_contra hn
  have hlarge : M * (M + 3) ≤ 3 * E := by omega
  obtain ⟨o⟩ := arithmetic_orbit hM hd hdM hdEven hp hq hE hE0 hfree hlarge
  have hM2 : M * M ≤ 3 * E := by nlinarith only [hlarge, hM]
  exact small_steps_false M d p q E o.h o.s o.e hM hModd hd hdEven hdM hp hq hE
    o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_pos o.end_lt
    o.abs_lower o.abs_upper o.q_congr o.e_congr o.d_bound hM2

/-- The arithmetic inequality in the exact strict form conjectured by Iannucci.
The application to weird numbers additionally uses M = 2^(k+1)-1. -/
theorem iannucci_arithmetic_bound {M d p q E : ℤ}
    (hM : 3 ≤ M) (hModd : Odd M)
    (hd : 2 ≤ d) (hdEven : Even d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) :
    3 * E < (M + 1) * (M + 2) := by
  have := block_free_abundance_bound hM hModd hd hdEven hdM hp hq hE hE0 hfree
  nlinarith only [this]

end WeirdAbundance

/-!
The divisor-sum bridge for Iannucci's abundance conjecture.
The binary-block argument follows the elementary setup in Iannucci (2015), §3.
The sigma lemmas also appear in the accepted Left to Solve proof by @ivillar.
-/

namespace WeirdAbundance

open Finset

lemma sigma_two_pow (k : ℕ) :
    (∑ d ∈ (2 ^ k).divisors, d) + 1 = 2 ^ (k + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ 2 (k + 1)]; omega

lemma proper_sigma_two_pow (k : ℕ) :
    (∑ d ∈ (2 ^ k).properDivisors, d) + 1 = 2 ^ k := by
  have h := sigma_two_pow k
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, pow_succ] at h
  omega

lemma binary_subset (k a : ℕ) (ha : a < 2 ^ (k + 1)) :
    ∃ s : Finset ℕ, s ⊆ (2 ^ k).divisors ∧ (∑ d ∈ s, d) = a := by
  induction k generalizing a with
  | zero =>
    have : a = 0 ∨ a = 1 := by norm_num at ha; omega
    rcases this with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hdvd : (2 ^ k).divisors ⊆ (2 ^ (k + 1)).divisors :=
      Nat.divisors_subset_of_dvd (by positivity) (pow_dvd_pow 2 (by omega))
    by_cases hlo : a < 2 ^ (k + 1)
    · obtain ⟨s, hs, hsum⟩ := ih a hlo
      exact ⟨s, hs.trans hdvd, hsum⟩
    · have hrem : a - 2 ^ (k + 1) < 2 ^ (k + 1) := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ] at ha
        omega
      obtain ⟨s, hs, hsum⟩ := ih (a - 2 ^ (k + 1)) hrem
      have hnot : 2 ^ (k + 1) ∉ s := by
        intro hmem
        have hh := Nat.divisor_le (hs hmem)
        have hpow : 2 ^ k < 2 ^ (k + 1) := by
          rw [pow_succ]
          have : 0 < (2 : ℕ) ^ k := by positivity
          omega
        omega
      refine ⟨insert (2 ^ (k + 1)) s, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Nat.mem_divisors_self _ (by positivity)
        · exact hdvd (hs hd)
      · rw [Finset.sum_insert hnot, hsum]
        omega

lemma prime_not_dvd_two_pow {p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ¬ p ∣ 2 ^ k := by
  intro h
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

lemma sigma_coprime_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d) =
      (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

lemma sigma_two_prime_product {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (∑ d ∈ (2 ^ k * p * q).divisors, d) =
      (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) := by
  have cp : (2 ^ k).Coprime p :=
    (Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm))
  have cq : (2 ^ k * p).Coprime q :=
    (Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm)).mul_left
      ((Nat.coprime_primes hp hq).mpr hpq)
  rw [sigma_coprime_mul cq, sigma_coprime_mul cp,
    hp.sum_divisors, hq.sum_divisors]
  have h := sigma_two_pow k
  have hh : (∑ d ∈ (2 ^ k).divisors, d) = 2 ^ (k + 1) - 1 := by omega
  rw [hh]

lemma sum_image_scale (s : Finset ℕ) {c : ℕ} (hc : 0 < c) :
    (∑ d ∈ s.image (fun x => c * x), d) = c * ∑ d ∈ s, d := by
  rw [Finset.sum_image]
  · exact (Finset.mul_sum ..).symm
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hc hab

lemma scaled_divisors_subset {s : Finset ℕ} {m c n : ℕ}
    (hs : s ⊆ m.divisors) (hdiv : c * m ∣ n) (hlt : c * m < n) :
    s.image (fun x => c * x) ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
  · exact (Nat.mul_dvd_mul_left c (Nat.dvd_of_mem_divisors (hs hx))).trans hdiv
  · exact (Nat.mul_le_mul_left c (Nat.divisor_le (hs hx))).trans_lt hlt

lemma scaled_proper_divisors_subset {s : Finset ℕ} {m c : ℕ}
    (hs : s ⊆ m.properDivisors) (hc : 0 < c) :
    s.image (fun x => c * x) ⊆ (c * m).properDivisors := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  have h := Nat.mem_properDivisors.mp (hs hx)
  exact Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left c h.1, Nat.mul_lt_mul_of_pos_left h.2 hc⟩

lemma pseudoperfect_mul {n c : ℕ} (hn : n.Pseudoperfect) (hc : 0 < c) :
    (c * n).Pseudoperfect := by
  obtain ⟨hn0, s, hs, hsum⟩ := hn
  refine ⟨Nat.mul_pos hc hn0, s.image (fun x => c * x),
    scaled_proper_divisors_subset hs hc, ?_⟩
  rw [sum_image_scale s hc, hsum]

lemma disjoint_binary_prime {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a b : Finset ℕ} (ha : a ⊆ (2 ^ k).divisors) :
    Disjoint a (b.image (fun x => p * x)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hb
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hb
  have hpd : p ∣ d := by rw [← heq]; exact dvd_mul_right p x
  exact prime_not_dvd_two_pow hp hp2 (hpd.trans (Nat.dvd_of_mem_divisors (ha hd)))

lemma pseudoperfect_two_pow_mul_of_small_prime {k p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hsmall : p < 2 ^ (k + 1)) : (2 ^ k * p).Pseudoperfect := by
  obtain ⟨s, hs, hsum⟩ := binary_subset k p hsmall
  let t := (2 ^ k).properDivisors.image (fun d => p * d)
  have hdis : Disjoint s t := disjoint_binary_prime hp hp2 hs
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  have hp0 := hp.pos
  have hlt : 2 ^ k < 2 ^ k * p := by nlinarith [hp.one_lt]
  have hss : s ⊆ (2 ^ k * p).properDivisors :=
    hs.trans (Nat.divisors_subset_properDivisors (by positivity) (dvd_mul_right _ _) hlt.ne)
  have hts : t ⊆ (2 ^ k * p).properDivisors := by
    simpa [t, mul_comm] using
      (scaled_proper_divisors_subset (s := (2 ^ k).properDivisors) (fun _ h => h) hp.pos)
  refine ⟨by positivity, s ∪ t, Finset.union_subset hss hts, ?_⟩
  rw [Finset.sum_union hdis, hsum]
  have ht : (∑ d ∈ t, d) = p * ∑ d ∈ (2 ^ k).properDivisors, d :=
    sum_image_scale _ hp.pos
  rw [ht]
  have hh := proper_sigma_two_pow k
  nlinarith

lemma weird_small_prime_lower {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hw : (2 ^ k * p * q).Weird) : 2 ^ (k + 1) ≤ p := by
  by_contra h
  have hps := pseudoperfect_two_pow_mul_of_small_prime hp hp2 (by omega : p < 2 ^ (k + 1))
  have hmul := pseudoperfect_mul hps hq.pos
  apply hw.2
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul

lemma disjoint_prime_blocks {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) {b c : Finset ℕ}
    (hc : c ⊆ (2 ^ k).divisors) :
    Disjoint (b.image (fun x => p * x)) (c.image (fun x => q * x)) := by
  apply Finset.disjoint_left.mpr
  intro d hb hc'
  obtain ⟨x, hx, hxd⟩ := Finset.mem_image.mp hb
  obtain ⟨y, hy, hyd⟩ := Finset.mem_image.mp hc'
  have hpd : p ∣ q * y := by
    rw [hyd, ← hxd]
    exact dvd_mul_right p x
  rcases hp.dvd_mul.mp hpd with hpq' | hpy
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq')
  · exact prime_not_dvd_two_pow hp hp2 (hpy.trans (Nat.dvd_of_mem_divisors (hc hy)))

lemma three_blocks_subset {k p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (ha : a < 2 ^ (k + 1)) (hb : b < 2 ^ (k + 1)) (hc : c < 2 ^ (k + 1)) :
    ∃ s : Finset ℕ, s ⊆ (2 ^ k * p * q).properDivisors ∧
      (∑ d ∈ s, d) = a + b * p + c * q := by
  obtain ⟨A, hA, hAs⟩ := binary_subset k a ha
  obtain ⟨B, hB, hBs⟩ := binary_subset k b hb
  obtain ⟨C, hC, hCs⟩ := binary_subset k c hc
  let BP := B.image (fun x => p * x)
  let CQ := C.image (fun x => q * x)
  have hab : Disjoint A BP := disjoint_binary_prime hp hp2 hA
  have hac : Disjoint A CQ := disjoint_binary_prime hq hq2 hA
  have hbc : Disjoint BP CQ := disjoint_prime_blocks hp hq hp2 hpq hC
  have habc : Disjoint (A ∪ BP) CQ := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hk0 : 0 < (2 : ℕ) ^ k := by positivity
  have hkp0 : 0 < 2 ^ k * p := Nat.mul_pos hk0 hp0
  have hkq0 : 0 < 2 ^ k * q := Nat.mul_pos hk0 hq0
  have hltp : 2 ^ k * p < 2 ^ k * p * q := by nlinarith only [hq.one_lt, hkp0]
  have hltq : 2 ^ k * q < 2 ^ k * p * q := by nlinarith only [hp.one_lt, hkq0]
  have hltk : 2 ^ k < 2 ^ k * p * q := by
    have : 2 ^ k ≤ 2 ^ k * p := by nlinarith only [hp.one_lt, hk0]
    exact this.trans_lt hltp
  have hAn : A ⊆ (2 ^ k * p * q).properDivisors := by
    apply hA.trans
    exact Nat.divisors_subset_properDivisors (by positivity)
      ((dvd_mul_right (2 ^ k) p).trans (dvd_mul_right (2 ^ k * p) q)) hltk.ne
  have hBn : BP ⊆ (2 ^ k * p * q).properDivisors := by
    apply scaled_divisors_subset hB
    · simpa [mul_comm] using (dvd_mul_right (2 ^ k * p) q)
    · simpa [mul_comm] using hltp
  have hCn : CQ ⊆ (2 ^ k * p * q).properDivisors := by
    apply scaled_divisors_subset hC
    · simpa [mul_comm, mul_left_comm, mul_assoc] using (dvd_mul_right (2 ^ k * q) p)
    · simpa [mul_comm] using hltq
  refine ⟨(A ∪ BP) ∪ CQ, Finset.union_subset (Finset.union_subset hAn hBn) hCn, ?_⟩
  rw [Finset.sum_union habc, Finset.sum_union hab, hAs]
  have hBP : (∑ d ∈ BP, d) = p * b := by
    dsimp only [BP]
    rw [sum_image_scale B hp.pos, hBs]
  have hCQ : (∑ d ∈ CQ, d) = q * c := by
    dsimp only [CQ]
    rw [sum_image_scale C hq.pos, hCs]
  rw [hBP, hCQ]
  ring

lemma excess_subset_impossible {n E : ℕ} (hw : n.Weird)
    (hbalance : (∑ d ∈ n.divisors, d) = 2 * n + E)
    {s : Finset ℕ} (hs : s ⊆ n.properDivisors) (hsum : (∑ d ∈ s, d) = E) : False := by
  apply hw.2
  refine ⟨hw.pos, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hproper := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hdiff := Finset.sum_sdiff hs (f := fun d => d)
  omega

lemma weird_three_blocks_free {k p q E : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hw : (2 ^ k * p * q).Weird)
    (hbalance : (∑ d ∈ (2 ^ k * p * q).divisors, d) = 2 * (2 ^ k * p * q) + E) :
    ¬ ∃ a b c : ℕ, a < 2 ^ (k + 1) ∧ b < 2 ^ (k + 1) ∧ c < 2 ^ (k + 1) ∧
      E = a + b * p + c * q := by
  rintro ⟨a, b, c, ha, hb, hc, hE⟩
  obtain ⟨s, hs, hsum⟩ := three_blocks_subset hp hq hp2 hq2 hpq ha hb hc
  exact excess_subset_impossible hw hbalance hs (hsum.trans hE.symm)

end WeirdAbundance

namespace WeirdAbundance

open Finset

/-- Iannucci's conjectured abundance bound for weird numbers `2^k p q`.
Here `p < q` are odd primes and `k ≥ 1`.  The divisor sum and the subtraction
are taken in the integers, so there is no truncated-subtraction convention. -/
theorem iannucci_weird_abundance (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    3 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) <
      (2 : ℤ) ^ (k + 1) * ((2 : ℤ) ^ (k + 1) + 1) := by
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
  have hresult := iannucci_arithmetic_bound hM hModd hd hdeven hdM hpZ hqZ hE hepos hfree
  have hmZ : (m : ℤ) + 1 = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hm
  have heZ : (∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ) = (e : ℤ) := by
    have hh : (∑ x ∈ n.divisors, (x : ℤ)) = 2 * (n : ℤ) + e := by
      have hc : ((∑ x ∈ n.divisors, x : ℕ) : ℤ) = 2 * (n : ℤ) + e := by
        exact_mod_cast hbalance
      simpa only [Nat.cast_sum] using hc
    omega
  change 3 * ((∑ x ∈ n.divisors, (x : ℤ)) - 2 * (n : ℤ)) < _
  rw [heZ]
  calc
    3 * (e : ℤ) < ((m : ℤ) + 1) * ((m : ℤ) + 2) := hresult
    _ = (2 : ℤ) ^ (k + 1) * ((2 : ℤ) ^ (k + 1) + 1) := by
      rw [show (m : ℤ) + 2 = ((m : ℤ) + 1) + 1 by ring, hmZ]

end WeirdAbundance
