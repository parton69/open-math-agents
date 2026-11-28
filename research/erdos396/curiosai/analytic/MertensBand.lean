import Erdos727.Analytic.MertensAP

namespace OMA.QuadraticInterval
open Finset Real Filter Topology

noncomputable def classPrimes (q : ℕ) (a : ZMod q) (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ => (p : ZMod q) = a

noncomputable def bandPrimes (q : ℕ) (a : ZMod q) (α β T : ℝ) : Finset ℕ :=
  (classPrimes q a (T^β)).filter fun p : ℕ => T^α < (p:ℝ)

private lemma sum_bandPrimes (q : ℕ) (a : ZMod q) {α β T : ℝ}
    (hT : 1 ≤ T) (hab : α ≤ β) :
    ∑ p ∈ bandPrimes q a α β T, (1:ℝ)/p =
      (∑ p ∈ classPrimes q a (T^β), (1:ℝ)/p) -
      (∑ p ∈ classPrimes q a (T^α), (1:ℝ)/p) := by
  have hTpos : 0<T := by linarith
  have habT := Real.rpow_le_rpow_of_exponent_le hT hab
  have hset : classPrimes q a (T^α) = (classPrimes q a (T^β)).filter (fun p : ℕ => ¬T^α < (p:ℝ)) := by
    ext p
    simp only [classPrimes,mem_filter,Nat.mem_primesLE,not_lt,
      Nat.le_floor_iff (Real.rpow_pos_of_pos hTpos α).le,
      Nat.le_floor_iff (Real.rpow_pos_of_pos hTpos β).le]
    grind
  rw [eq_sub_iff_add_eq,bandPrimes,hset,sum_filter_add_sum_filter_not]

/-- Exact asymptotic for a power band and a fixed reduced residue class.
The theorem invokes Land's formal Mertens theorem for arbitrary nonzero modulus. -/
theorem reciprocal_class_band {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) :
    Tendsto (fun T : ℝ => ∑ p ∈ bandPrimes q a α β T, (1:ℝ)/p) atTop
      (𝓝 ((Nat.totient q:ℝ)⁻¹ * log (β/α))) := by
  obtain ⟨B,C,hM⟩ := Erdos727.mertensAP_of_neZero q a ha
  let err (x : ℝ) := (∑ p ∈ classPrimes q a x, (1:ℝ)/p) -
    (Nat.totient q:ℝ)⁻¹ * log (log x) - B
  have herr : Tendsto err atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      ((tendsto_const_nhds (x:=C)).div_atTop Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact hM x hx
  have hβ : 0<β := hα.trans_le hab
  have hx := (herr.comp (tendsto_rpow_atTop hβ)).sub (herr.comp (tendsto_rpow_atTop hα))
  have h := hx.add (tendsto_const_nhds (x:=(Nat.totient q:ℝ)⁻¹*log (β/α)))
  simp only [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hTpos : 0<T := by linarith
  rw [sum_bandPrimes q a hT.le hab]
  change err (T^β) - err (T^α) + _ = _
  dsimp only [err]
  rw [Real.log_rpow hTpos,Real.log_rpow hTpos,
    Real.log_mul hβ.ne' (Real.log_pos hT).ne',Real.log_mul hα.ne' (Real.log_pos hT).ne',
    Real.log_div hβ.ne' hα.ne']
  ring

end OMA.QuadraticInterval
#print axioms OMA.QuadraticInterval.reciprocal_class_band
