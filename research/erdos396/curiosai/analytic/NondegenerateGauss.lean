import Mathlib

/-! Quadratic Gauss orthogonality survives arbitrary polynomial perturbations
multiplied by a nilpotent element of a finite commutative ring. For ZMod (p^m)
the perturbing coefficient p is nilpotent. -/

namespace OMA.NondegenerateGauss

open Polynomial Finset
variable {R : Type*} [CommRing R]

lemma divided_difference (P : R[X]) (v : R) :
    ∃ Q : R[X], ∀ x : R, P.eval (x+v)-P.eval x=v*Q.eval x := by
  have h := Polynomial.sub_dvd_eval_sub (X+C v : R[X]) X (P.map C)
  simp only [add_sub_cancel_left,Polynomial.eval_map,Polynomial.eval₂_C_X] at h
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,fun x => ?_⟩
  have := congrArg (Polynomial.eval x) hQ
  have hx : (P.eval₂ C (X+C v)).eval x=P.eval (x+v) := by
    change (P.comp (X+C v)).eval x=_
    simp [Polynomial.eval_comp]
  simpa only [eval_sub,eval_mul,eval_C,hx] using this

lemma permuted [Finite R] {B n : R} (hB : IsUnit B) (hn : IsNilpotent n)
    (P : R[X]) (C : R) : Function.Bijective (fun x : R => B*x+n*P.eval x+C) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  obtain ⟨q,hq⟩ := Polynomial.sub_dvd_eval_sub x y P
  have u := ((Commute.all n q).isNilpotent_mul_right hn).isUnit_add_left_of_commute hB (Commute.all _ _)
  have hz : (B+n*q)*(x-y)=0 := by linear_combination h - n*hq
  exact sub_eq_zero.mp (u.mul_right_inj.mp (by simpa using hz : (B+n*q)*(x-y)=(B+n*q)*0))

/-- Exact autocorrelation of the phase at every additive shift over a finite
commutative ring. -/
theorem autocorrelation [Fintype R] [DecidableEq R] {K : Type*} [CommRing K] [IsDomain K]
    (ψ : AddChar R K) (hψ : ψ.IsPrimitive) {A n : R} (hA : IsUnit (2*A)) (hn : IsNilpotent n)
    (B C : R) (P : R[X]) (v : R) :
    let G := fun x : R => A*x^2 + B*x + C + n*P.eval x
    ∑ x : R, ψ (G (x+v)-G x) = if v=0 then (Fintype.card R : K) else 0 := by
  dsimp only
  obtain ⟨Q,hQ⟩ := divided_difference P v
  let f (x : R) := 2*A*x+n*Q.eval x+(A*v+B)
  let e := Equiv.ofBijective f (permuted hA hn Q _)
  have diff (x : R) :
      (A*(x+v)^2+B*(x+v)+C+n*P.eval (x+v))-(A*x^2+B*x+C+n*P.eval x)=f x*v := by
    dsimp [f]; linear_combination n * hQ x
  simp_rw [diff]
  apply (e.sum_comp (fun z => ψ (z*v))).trans
  have h := AddChar.sum_mulShift v hψ
  by_cases hv : v=0
  · subst v; simp
  · simpa [hv] using h

/-- The complete character sum times its opposite-phase sum is exactly the
cardinality. For the complex exponential the second factor is its conjugate. -/
theorem gauss_product [Fintype R] [DecidableEq R] {K : Type*} [CommRing K] [IsDomain K]
    (ψ : AddChar R K) (hψ : ψ.IsPrimitive) {A n : R} (hA : IsUnit (2*A)) (hn : IsNilpotent n)
    (B C : R) (P : R[X]) :
    let G := fun x : R => A*x^2 + B*x + C + n*P.eval x
    (∑ x : R, ψ (G x))*(∑ y : R, ψ (-G y))=(Fintype.card R : K) := by
  let G (x : R) := A*x^2+B*x+C+n*P.eval x
  change (∑ x : R, ψ (G x))*(∑ y : R, ψ (-G y))=_
  calc _ = ∑ y : R, ∑ x : R, ψ (G x-G y) := by
          rw [Finset.mul_sum]; apply sum_congr rfl; intro y _
          rw [Finset.sum_mul]; apply sum_congr rfl; intro x _
          rw [sub_eq_add_neg]
          exact (ψ.map_add_eq_mul (G x) (-G y)).symm
    _ = ∑ y : R, ∑ v : R, ψ (G (y+v)-G y) := by
          apply sum_congr rfl; intro y _
          exact (Equiv.sum_comp (Equiv.addLeft y) (fun x => ψ (G x-G y))).symm
    _ = ∑ v : R, ∑ y : R, ψ (G (y+v)-G y) := Finset.sum_comm
    _ = ∑ v : R, if v=0 then (Fintype.card R : K) else 0 := by
          apply sum_congr rfl; intro v _
          exact autocorrelation ψ hψ hA hn B C P v
    _ = _ := by simp

/-- Exact absolute value of the complete exponential sum. -/
theorem gauss_norm [Fintype R] [DecidableEq R]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) {A n : R} (hA : IsUnit (2*A)) (hn : IsNilpotent n)
    (B C : R) (P : R[X]) :
    ‖∑ x : R, ψ (A*x^2+B*x+C+n*P.eval x)‖ = Real.sqrt (Fintype.card R) := by
  let G (x : R) := A*x^2+B*x+C+n*P.eval x
  have hneg (x : R) : ψ (-x)=starRingEnd ℂ (ψ x) := by
    have hunit : ‖ψ x‖=1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α:=R))).mp
      rw [← norm_pow,← ψ.map_nsmul_eq_pow,card_nsmul_eq_zero,ψ.map_zero_eq_one,norm_one]
    rw [ψ.map_neg_eq_inv]
    exact Complex.inv_eq_conj hunit
  have hg := gauss_product ψ hψ hA hn B C P
  change (∑ x : R, ψ (G x))*(∑ y : R, ψ (-G y))=(Fintype.card R : ℂ) at hg
  simp_rw [hneg] at hg
  rw [← map_sum (starRingEnd ℂ), Complex.mul_conj,Complex.normSq_eq_norm_sq] at hg
  have hsq : ‖∑ x : R, ψ (G x)‖^2 = (Fintype.card R : ℝ) := by exact_mod_cast hg
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm |>.symm

/-- Specialization used for prime-power Fourier completion. The class of p is
nilpotent modulo p^m, for all m≥1. -/
theorem zmod_gauss_norm (p m : ℕ) [NeZero p]
    (A B C : ZMod (p^m)) (hA : IsUnit (2*A)) (P : Polynomial (ZMod (p^m))) :
    ‖∑ x : ZMod (p^m), ZMod.stdAddChar (A*x^2+B*x+C+(p:ZMod (p^m))*P.eval x)‖ =
      Real.sqrt (p^m:ℕ) := by
  have hn : IsNilpotent (p : ZMod (p^m)) := by
    refine ⟨m,?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simpa only [ZMod.card] using gauss_norm ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar _) hA hn B C P

end OMA.NondegenerateGauss
#print axioms OMA.NondegenerateGauss.gauss_product

#print axioms OMA.NondegenerateGauss.zmod_gauss_norm
