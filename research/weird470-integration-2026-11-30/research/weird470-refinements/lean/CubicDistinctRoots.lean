import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two distinct roots of the normalized cubic

This elementary algebraic lemma closes the root-condition step used in the
paper application of polynomial S-part finiteness. It is valid in every
algebraically closed field of characteristic zero, not just the complexes.
It neither states nor assumes a Diophantine finiteness theorem.
-/

namespace WeirdAbundance.CubicDistinctRoots

open Polynomial

noncomputable def normalizedCubic (K : Type*) [Field K] [CharZero K] (a b : ℚ) : K[X] :=
  X^3 + C (a : K)*X^2 + C (b : K)*X + 1

theorem normalized_cubic_two_distinct_roots
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (a b : ℚ) (ha : a < 3) :
    ∃ x y : K, x ≠ y ∧ IsRoot (normalizedCubic K a b) x ∧
      IsRoot (normalizedCubic K a b) y := by
  classical
  let P := normalizedCubic K a b
  have hmonic : P.Monic := by dsimp [P, normalizedCubic]; monicity!
  have hdegree : P.degree = 3 := by dsimp [P, normalizedCubic]; compute_degree!
  have hnatdegree : P.natDegree = 3 := by dsimp [P, normalizedCubic]; compute_degree!
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by rw [hdegree]; norm_num)
  by_contra htwo
  have hall : ∀ w ∈ P.roots, w = z := by
    intro w hw
    by_contra hne
    exact htwo ⟨w, z, hne, (mem_roots hmonic.ne_zero).mp hw, hz⟩
  have hroots : P.roots = Multiset.replicate 3 z := by
    apply Multiset.eq_replicate.mpr
    exact ⟨(IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hnatdegree, hall⟩
  have hfactor : P = (X-C z)^3 := by
    rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hmonic, hroots]
    simp only [Multiset.map_replicate, Multiset.prod_replicate]
  have hexpand : (X-C z)^3 =
      X^3 + C (-3*z)*X^2 + C (3*z^2)*X + C (-z^3) := by
    simp only [map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hc2 : (a : K) = -3*z := by
    have h := congrArg (fun f : K[X] => f.coeff 2) hfactor
    rw [hexpand] at h
    simp only [P, normalizedCubic, coeff_add, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C, coeff_one] at h
    norm_num at h
    simpa only [neg_mul] using h
  have hc0 : (1 : K) = -z^3 := by
    have h := congrArg (fun f : K[X] => f.coeff 0) hfactor
    rw [hexpand] at h
    simp only [P, normalizedCubic, coeff_add, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C, coeff_one] at h
    norm_num at h
    exact h
  have hzq : z = ((-a/3 : ℚ) : K) := by
    push_cast
    apply (eq_div_iff (by norm_num : (3 : K) ≠ 0)).mpr
    linear_combination hc2
  have hqcast : (((-a/3 : ℚ) : K))^3 = (-1 : K) := by
    rw [← hzq]
    linear_combination hc0
  have hqpow : (-a/3 : ℚ)^3 = (-1 : ℚ)^3 := by
    norm_num
    exact_mod_cast hqcast
  have hqeq : (-a/3 : ℚ) = -1 :=
    (show Odd (3 : ℕ) by decide).pow_injective hqpow
  linarith

#print axioms normalized_cubic_two_distinct_roots

end WeirdAbundance.CubicDistinctRoots
