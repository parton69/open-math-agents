import Mathlib

/-! Finite arithmetic and the two-moment estimate for Erdős 396. -/

namespace OMA.Deficit

open Finset

theorem prime_window_term {p n H : ℕ} (hp : p.Prime) (hit : p ∣ n.descFactorial H) :
    ∃ h < H, p ∣ n-h := by
  induction H with
  | zero => simp [hp.not_dvd_one] at hit
  | succ H ih =>
    rw [Nat.descFactorial_succ] at hit
    rcases hp.dvd_mul.mp hit with hd | hd
    · exact ⟨H, by omega, hd⟩
    · obtain ⟨h,hh,hm⟩ := ih hd
      exact ⟨h, by omega, hm⟩

/-- A large prime factor of the descending window that exceeds sqrt(2n) does
not divide the central binomial coefficient even once. -/
theorem window_prime_absent {p n H : ℕ} (hp : p.Prime) (hH : H ≤ n)
    (cut : 2*H < p) (large : 2*n < p^2) (hit : p ∣ n.descFactorial H) :
    ¬ p ∣ n.centralBinom := by
  obtain ⟨h,hh,hd⟩ := prime_window_term hp hit
  have rem : n % p = h := by
    obtain ⟨u,hu⟩ := hd
    have e : n=h+p*u := by omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have val : n.centralBinom.factorization p = 0 := by
    change ((2*n).choose n).factorization p=0
    rw [Nat.factorization_choose hp (by omega : n ≤ 2*n) (Nat.lt_succ_self _)]
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Ico, not_le]
    intro i hi
    rw [show 2*n-n=n by omega]
    by_cases e : i=1
    · subst i
      simp [rem]
      omega
    · have hle : 2 ≤ i := by omega
      have pbig : 2*n<p^i := large.trans_le (pow_le_pow_right' hp.one_le hle)
      rw [Nat.mod_eq_of_lt (by omega : n<p^i)]
      omega
  intro hd
  have hpos := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n) (k:=1)).mp
    (by simpa using hd)
  omega

private theorem adjacent_nonnegative (q j : ℕ) :
    (0:ℝ) ≤ ((q:ℝ)-j)*(q-j-1) := by
  by_cases h : q≤j
  · have hh : (q:ℝ)≤j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hh : (j:ℝ)+1≤q := by exact_mod_cast (show j+1≤q by omega)
    exact mul_nonneg (by linarith) (by linarith)

/-- The adjacent-root quadratic majorant for integer counts with arbitrary
nonnegative weights, before taking limits or assuming any moment model. -/
theorem weighted_two_moment_bound {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (Q : ι → ℕ) (H j : ℕ) (hw : ∀ a ∈ S, 0≤w a) :
    (((H:ℝ)-j)*(H-j-1))*(∑ a ∈ S.filter (fun a => Q a=H), w a) ≤
      (∑ a ∈ S, w a*(Q a:ℝ)*(Q a-1)) -
      2*j*(∑ a ∈ S, w a*(Q a:ℝ)) +
      (j:ℝ)*(j+1)*(∑ a ∈ S, w a) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ S, (if Q a=H then w a*(((H:ℝ)-j)*(H-j-1)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> ring
    _ ≤ ∑ a ∈ S, w a*(((Q a:ℝ)-j)*(Q a-j-1)) := by
      apply Finset.sum_le_sum
      intro a ha
      split_ifs with h
      · rw [h]
      · exact mul_nonneg (hw a ha) (adjacent_nonnegative _ _)
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring

/-- Exact integer-polynomial coefficients at 18 offsets. -/
theorem weighted_eighteen {ι : Type*} (S : Finset ι) (w : ι → ℝ) (Q : ι → ℕ)
    (hw : ∀ a ∈ S, 0≤w a) :
    156*(∑ a ∈ S.filter (fun a => Q a=18), w a) ≤
      (∑ a ∈ S, w a*(Q a:ℝ)*(Q a-1)) -
      10*(∑ a ∈ S, w a*(Q a:ℝ)) + 30*(∑ a ∈ S, w a) := by
  have e := weighted_two_moment_bound S w Q 18 5 hw
  norm_num at e
  exact e

end OMA.Deficit

#print axioms OMA.Deficit.window_prime_absent
#print axioms OMA.Deficit.weighted_two_moment_bound
#print axioms OMA.Deficit.weighted_eighteen
