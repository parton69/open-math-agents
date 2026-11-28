import MertensBand
import ProgressionDigit

namespace OMA.QuadraticInterval

open Finset Real Filter Topology

/-- On any fixed reduced prime class in an intermediate power band, the exact
asymptotic bad upper-digit mass is half its reciprocal prime mass. The interval
endpoints and cofactor residues can depend arbitrarily on the prime and T. -/
theorem bad_upper_class_density {q M : ℕ} [NeZero q] (hM : 0 < M)
    (r : ZMod q) (hr : IsUnit r) {α β : ℝ} (hα : 0 < α) (hab : α ≤ β)
    (hβ : β < 2/3) (a b L : ℝ → ℕ → ℕ)
    (hparam : ∀ᶠ T in atTop, ∀ p ∈ bandPrimes q r α β T,
      L T p ≤ p ∧ |(L T p : ℝ) - T/p| ≤ 1) :
    Tendsto (fun T : ℝ => (∑ p ∈ bandPrimes q r α β T,
      (badUpperCount p M (a T p) (b T p) (L T p) : ℝ))/T)
      atTop (𝓝 ((Nat.totient q : ℝ)⁻¹ * log (β/α)/2)) := by
  have hcap := (tendsto_rpow_atTop hα).eventually_ge_atTop (max 2 (M:ℝ))
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hparam.and hcap)
  let S (T:ℝ) := if Z ≤ T then bandPrimes q r α β T else ∅
  have hs : ∀ T, 1 ≤ T → ∀ p ∈ S T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ M ∧
      (p:ℝ) ≤ T^β ∧ L T p ≤ p ∧ |(L T p:ℝ) - T/p| ≤ 1 := by
    intro T hT p hp
    by_cases hZT : Z ≤ T
    · have hp' : p ∈ bandPrimes q r α β T := by simpa [S,hZT] using hp
      obtain ⟨hgeom,hpow⟩ := hZ T hZT
      have hPlarge : max 2 (M:ℝ) < p := hpow.trans_lt (mem_filter.mp hp').2
      have hP2 : (2:ℝ) < p := (le_max_left ..).trans_lt hPlarge
      have hPM : M < p := by exact_mod_cast ((le_max_right ..).trans_lt hPlarge : (M:ℝ)<p)
      have hg := Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp').1).1
      exact ⟨hg.2,by exact_mod_cast hP2.ne', Nat.not_dvd_of_pos_of_lt hM hPM,
        (Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0<T) β).le).mp hg.1,
        hgeom p hp'⟩
    · simp [S,hZT] at hp
  have hcore := normalized_badUpperCount hβ M S a b L hs
  have hcore' : Tendsto (fun T : ℝ => (∑ p ∈ bandPrimes q r α β T,
      (badUpperCount p M (a T p) (b T p) (L T p):ℝ))/T -
      (∑ p ∈ bandPrimes q r α β T, (1:ℝ)/p)/2) atTop (𝓝 0) := by
    apply hcore.congr'
    filter_upwards [eventually_ge_atTop Z] with T hT
    simp [S,hT]
  have h := hcore'.add ((reciprocal_class_band r hr hα hab).div_const 2)
  simpa only [zero_add,sub_add_cancel] using h

/-- The count of parameters in any single progression of step p is naturally
either floor or ceiling of T/p. For the intermediate band it is then at most p. -/
theorem bad_upper_class_density_of_rounding {q M : ℕ} [NeZero q] (hM : 0 < M)
    (r : ZMod q) (hr : IsUnit r) {α β : ℝ} (hα : 1/2 ≤ α) (hab : α ≤ β)
    (hβ : β < 2/3) (a b L : ℝ → ℕ → ℕ)
    (hLen : ∀ᶠ T in atTop, ∀ p ∈ bandPrimes q r α β T,
      L T p = ⌊T/(p:ℝ)⌋₊ ∨ L T p = ⌈T/(p:ℝ)⌉₊) :
    Tendsto (fun T : ℝ => (∑ p ∈ bandPrimes q r α β T,
      (badUpperCount p M (a T p) (b T p) (L T p):ℝ))/T)
      atTop (𝓝 ((Nat.totient q:ℝ)⁻¹ * log (β/α)/2)) := by
  apply bad_upper_class_density hM r hr (by linarith) hab hβ a b L
  filter_upwards [eventually_ge_atTop (1:ℝ),hLen] with T hT hround
  intro p hp
  have hTpos : 0<T := by linarith
  have hpow : T^(1/2:ℝ) < (p:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hT hα).trans_lt (mem_filter.mp hp).2
  rw [← Real.sqrt_eq_rpow] at hpow
  have hpR : (0:ℝ)<p := (Real.sqrt_nonneg _).trans_lt hpow
  have hTdiv : T/(p:ℝ) < p := by
    apply (div_lt_iff₀ hpR).mpr
    nlinarith [Real.sq_sqrt hTpos.le,mul_self_lt_mul_self (Real.sqrt_nonneg T) hpow]
  have hnn : 0 ≤ T/(p:ℝ) := by positivity
  rcases hround p hp with hl | hl
  · rw [hl]
    exact ⟨Nat.floor_le_of_le hTdiv.le,abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (T/(p:ℝ))],
      by linarith [Nat.floor_le hnn]⟩⟩
  · rw [hl]
    exact ⟨Nat.ceil_le.mpr hTdiv.le,abs_le.mpr ⟨by linarith [Nat.le_ceil (T/(p:ℝ))],
      by linarith [Nat.ceil_lt_add_one hnn]⟩⟩

end OMA.QuadraticInterval

#print axioms OMA.QuadraticInterval.bad_upper_class_density_of_rounding
