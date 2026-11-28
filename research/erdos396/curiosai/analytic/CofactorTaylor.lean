import Mathlib

/-! Taylor coefficients along a prime residue class. These determine the exact
degree of every fixed simultaneous-digit Fourier mode modulo integers. -/

namespace OMA.CofactorTaylor
open Polynomial
variable {R : Type*} [CommRing R]

/-- If F(b) = i + p*c, this polynomial is (F(b+pX)-i)/p. Its definition works
without division, including over rings with zero divisors. -/
noncomputable def cofactor (F : R[X]) (p b c : R) : R[X] :=
  C c + X * ((taylor b F).divX.comp (C p*X))

theorem cofactor_eval (F : R[X]) (p b c i : R) (hb : F.eval b=i+p*c) (u : R) :
    F.eval (b+p*u) = i+p*(cofactor F p b c).eval u := by
  have h := congrArg (Polynomial.eval (p*u)) (Polynomial.X_mul_divX_add (taylor b F))
  simp only [eval_add,eval_mul,eval_X,eval_C,taylor_coeff_zero,taylor_eval] at h
  simp only [cofactor,eval_add,eval_C,eval_mul,eval_X,eval_comp]
  rw [add_comm b (p*u),←h,hb]
  ring

theorem cofactor_coeff_succ (F : R[X]) (p b c : R) (k : ℕ) :
    (cofactor F p b c).coeff (k+1) = (hasseDeriv (k+1) F).eval b * p^k := by
  simp only [cofactor,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,comp_C_mul_X_coeff,
    coeff_divX,taylor_coeff]

/-- Every coefficient beyond digit m vanishes modulo p^m. -/
theorem higher_coefficient_dvd (F : ℤ[X]) (p b c : ℤ) {k m : ℕ} (hk : m<k) :
    p^m ∣ (cofactor F p b c).coeff k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [cofactor_coeff_succ]
  exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _

/-- A unit top Fourier frequency and a nonzero divided derivative give exact
denominator p at the leading coefficient after scaling by p^(m+1). -/
theorem top_coefficient_not_dvd (F : ℤ[X]) {p : ℕ} (hp : p.Prime)
    (b c H : ℤ) (m : ℕ) (hH : ¬(p:ℤ)∣H)
    (hD : ¬(p:ℤ)∣(hasseDeriv (m+1) F).eval b) :
    ¬(p:ℤ)^(m+1) ∣ H*(cofactor F p b c).coeff (m+1) := by
  rw [cofactor_coeff_succ,mul_left_comm H]
  rw [pow_succ]
  intro h
  have h' : (p:ℤ)^m*p ∣ (p:ℤ)^m*(H*(hasseDeriv (m+1) F).eval b) := by
    convert! h using 1; ring
  have hdiv := (mul_dvd_mul_iff_left (pow_ne_zero m (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0))).mp h'
  exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp hdiv).elim hH hD

end OMA.CofactorTaylor

#print axioms OMA.CofactorTaylor.cofactor_eval
#print axioms OMA.CofactorTaylor.higher_coefficient_dvd
#print axioms OMA.CofactorTaylor.top_coefficient_not_dvd
