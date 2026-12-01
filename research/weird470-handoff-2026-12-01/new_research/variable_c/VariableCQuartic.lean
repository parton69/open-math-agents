/-
Extension of the quartic irreducibility theorem to every nonnegative integer
parameter. Compilation status and axioms are recorded separately.
-/
import VariableCPolynomials
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace WeirdAbundance.VariableCQuartic

open Polynomial VariableCPolynomials

noncomputable def shiftedPoly (x : ℤ) : ℤ[X] :=
  X^4-C (3*(x+1))*X^3+C (3*(x+1)^2-1)*X^2+
    C (2-3*x^2-3*x)*X-1

theorem shifted_monic (x : ℤ) : (shiftedPoly x).Monic := by
  dsimp [shiftedPoly]
  monicity!

theorem shifted_degree (x : ℤ) : (shiftedPoly x).natDegree = 4 := by
  dsimp [shiftedPoly]
  compute_degree!

theorem shift_identity (x : ℤ) :
    (secondPoly x).comp (X+C (-x-1)) = shiftedPoly x := by
  simp only [secondPoly,shiftedPoly,add_comp,sub_comp,mul_comp,pow_comp,C_comp,X_comp]
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_neg]
  ring

theorem shifted_no_integer_root (x : ℤ) (hx : 0 ≤ x) (u : ℤ) :
    ¬ (shiftedPoly x).IsRoot u := by
  intro hroot
  change (shiftedPoly x).eval u = 0 at hroot
  simp only [shiftedPoly,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one] at hroot
  have unit : u*(u^3-3*(x+1)*u^2+(3*(x+1)^2-1)*u+2-3*x^2-3*x) = 1 := by
    nlinarith only [hroot]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one unit with one | negone
  · rw [one] at hroot
    nlinarith only [hroot]
  · rw [negone] at hroot
    nlinarith only [hroot,hx,sq_nonneg x]

private theorem monic_quadratic_form (q : ℤ[X]) (hq : q.Monic)
    (hd : q.natDegree = 2) :
    q = X^2+C (q.coeff 1)*X+C (q.coeff 0) := by
  have hc : q.coeff 2 = 1 := by simpa only [hd] using hq.coeff_natDegree
  ext i
  by_cases hi : i < 3
  · interval_cases i <;> simp [hc]
  · have hh : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hh,coeff_X,coeff_C,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show 0 ≠ i by omega,show 1 ≠ i by omega]

private theorem quadratic_product (a b e f : ℤ) :
    (X^2+C a*X+C e)*(X^2+C b*X+C f : ℤ[X]) =
      X^4+C (a+b)*X^3+C (e+f+a*b)*X^2+C (a*f+b*e)*X+C (e*f) := by
  simp only [map_add,map_mul]
  ring

theorem shifted_irreducible (x : ℤ) (hx : 0 < x) :
    Irreducible (shiftedPoly x) := by
  have hne : shiftedPoly x ≠ 1 := by
    intro hh
    have := congrArg natDegree hh
    simp [shifted_degree] at this
  apply ((shifted_monic x).irreducible_iff_lt_natDegree_lt hne).2
  intro q hq hdegree hdiv
  rw [shifted_degree] at hdegree
  simp only [Finset.mem_Ioc] at hdegree
  have hcases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hcases with one | two
  · apply shifted_no_integer_root x hx.le (-(q.coeff 0))
    apply eval_eq_zero_of_dvd_of_eval_eq_zero hdiv
    rw [hq.eq_X_add_C one]
    simp only [eval_add,eval_X,eval_C,coeff_add,coeff_X_zero,coeff_C_zero,zero_add,neg_add_cancel]
  · obtain ⟨r,hqr⟩ := hdiv
    have hr : r.Monic := hq.of_mul_monic_left (hqr ▸ shifted_monic x)
    have hrdeg : r.natDegree = 2 := by
      have hh := congrArg natDegree hqr
      rw [shifted_degree,hq.natDegree_mul hr,two] at hh
      omega
    have heq : X^4+C (q.coeff 1+r.coeff 1)*X^3+
        C (q.coeff 0+r.coeff 0+q.coeff 1*r.coeff 1)*X^2+
        C (q.coeff 1*r.coeff 0+r.coeff 1*q.coeff 0)*X+
        C (q.coeff 0*r.coeff 0) = shiftedPoly x := by
      rw [← quadratic_product,← monic_quadratic_form q hq two,
        ← monic_quadratic_form r hr hrdeg]
      exact hqr.symm
    have hzero := congrArg (fun f : ℤ[X] => f.coeff 0) heq
    have hthree := congrArg (fun f : ℤ[X] => f.coeff 3) heq
    have htwo := congrArg (fun f : ℤ[X] => f.coeff 2) heq
    norm_num [shiftedPoly] at hzero hthree htwo
    have constants : q.coeff 0+r.coeff 0 = 0 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hzero with hp | hm
      · rw [hp] at hzero ⊢
        omega
      · rw [hm] at hzero ⊢
        omega
    rw [constants,zero_add] at htwo
    have nonnegative : 0 ≤ (q.coeff 1-r.coeff 1)^2 := sq_nonneg _
    have product := congrArg (fun z : ℤ => z^2) hthree
    have hxone : 1 ≤ x := hx
    nlinarith only [htwo,product,nonnegative,hxone,sq_nonneg (x-1)]

/-- The quartic is irreducible at every nonnegative integer x, without parity restriction. -/
theorem second_irreducible_nonnegative (x : ℤ) (hx : 0 ≤ x) :
    Irreducible (secondPoly x) := by
  rcases eq_or_lt_of_le hx with zero | positive
  · subst x
    exact second_irreducible 0 (by norm_num)
  · have mapped : Irreducible ((algEquivAevalXAddC (-x-1)) (secondPoly x)) := by
      change Irreducible ((secondPoly x).comp (X+C (-x-1)))
      rw [shift_identity]
      exact shifted_irreducible x positive
    exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (-x-1))).1 mapped

/-- Explicit rational-polynomial form of the cubic irreducibility result. -/
theorem first_irreducible_rat (x : ℤ) (hx : 0 < x) :
    Irreducible ((firstPoly x).map (Int.castRingHom ℚ)) := by
  exact ((first_monic x).isPrimitive.Int.irreducible_iff_irreducible_map_cast).1
    (first_irreducible x hx)

/-- Explicit rational-polynomial form of the strengthened quartic result. -/
theorem second_irreducible_rat (x : ℤ) (hx : 0 ≤ x) :
    Irreducible ((secondPoly x).map (Int.castRingHom ℚ)) := by
  exact ((second_monic x).isPrimitive.Int.irreducible_iff_irreducible_map_cast).1
    (second_irreducible_nonnegative x hx)

end WeirdAbundance.VariableCQuartic
