import NondegenerateGauss

namespace OMA.NondegenerateGauss

open Polynomial Finset
variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- Off the kernel of multiplication by a, all the autocorrelations vanish. -/
theorem scaled_autocorrelation (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    {A n : R} (hA : IsUnit (2*A)) (hn : IsNilpotent n) (a L B C : R) (P : R[X]) (v : R) :
    let G := fun x : R => L*x+C+a*(A*x^2+B*x+n*P.eval x)
    ∑ x : R, ψ (G (x+v)-G x) =
      if a*v=0 then ψ (L*v)*(Fintype.card R : ℂ) else 0 := by
  dsimp only
  obtain ⟨Q,hQ⟩ := divided_difference P v
  let f (x : R) := 2*A*x+n*Q.eval x+(A*v+B)
  let e := Equiv.ofBijective f (permuted hA hn Q _)
  have diff (x : R) :
      (L*(x+v)+C+a*(A*(x+v)^2+B*(x+v)+n*P.eval (x+v)))-
      (L*x+C+a*(A*x^2+B*x+n*P.eval x)) = L*v+f x*(a*v) := by
    dsimp [f]; linear_combination a*n*hQ x
  simp_rw [diff,ψ.map_add_eq_mul]
  rw [← Finset.mul_sum]
  change ψ (L*v)*(∑ x, ψ (e x*(a*v)))=_
  rw [e.sum_comp (fun z => ψ (z*(a*v)))]
  have h := AddChar.sum_mulShift (a*v) hψ
  by_cases hv : a*v = 0
  · simp [hv]
  · simpa [hv] using congrArg (fun x => ψ (L*v)*x) h

/-- Express the square of the Fourier norm as a character sum over the kernel
of multiplication by a. -/
theorem scaled_spectrum_squared (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    {A n : R} (hA : IsUnit (2*A)) (hn : IsNilpotent n) (a L B C : R) (P : R[X]) :
    let G := fun x : R => L*x+C+a*(A*x^2+B*x+n*P.eval x)
    (‖∑ x : R, ψ (G x)‖^2 : ℂ) =
      (Fintype.card R : ℂ)*∑ v : R, if a*v=0 then ψ (L*v) else 0 := by
  let G (x : R) := L*x+C+a*(A*x^2+B*x+n*P.eval x)
  have hneg (x : R) : ψ (-x)=starRingEnd ℂ (ψ x) := by
    have hunit : ‖ψ x‖=1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α:=R))).mp
      rw [← norm_pow,← ψ.map_nsmul_eq_pow,card_nsmul_eq_zero,ψ.map_zero_eq_one,norm_one]
    rw [ψ.map_neg_eq_inv]; exact Complex.inv_eq_conj hunit
  change (‖∑ x : R, ψ (G x)‖:ℂ)^2=_
  calc _ = (∑ x : R, ψ (G x))*(∑ y : R, ψ (-G y)) := by
            simp_rw [hneg]; rw [← map_sum (starRingEnd ℂ), Complex.mul_conj,Complex.normSq_eq_norm_sq]
            norm_cast
       _ = ∑ y : R, ∑ x : R, ψ (G x-G y) := by
            rw [Finset.mul_sum]; apply sum_congr rfl; intro y _
            rw [Finset.sum_mul]; apply sum_congr rfl; intro x _
            rw [sub_eq_add_neg]; exact (ψ.map_add_eq_mul ..).symm
       _ = ∑ y : R, ∑ v : R, ψ (G (y+v)-G y) := by
            apply sum_congr rfl; intro y _
            exact (Equiv.sum_comp (Equiv.addLeft y) (fun x => ψ (G x-G y))).symm
       _ = ∑ v : R, ∑ y : R, ψ (G (y+v)-G y) := Finset.sum_comm
       _ = _ := by
            rw [Finset.mul_sum]; apply sum_congr rfl; intro v _
            rw [scaled_autocorrelation ψ hψ hA hn a L B C P v]
            split <;> simp [mul_comm]

private lemma zmod_kernel_iff (p q : ℕ) [NeZero p] [NeZero q] (v : ZMod (p*q)) :
    (p:ZMod (p*q))*v=0 ↔ q∣v.val := by
  have h : (p:ZMod (p*q))*v=((p*v.val:ℕ):ZMod (p*q)) := by simp
  rw [h,ZMod.natCast_eq_zero_iff,Nat.mul_dvd_mul_iff_left (NeZero.pos p)]

private def zmod_kernel_equiv (p q : ℕ) [NeZero p] [NeZero q] :
    {v : ZMod (p*q) // (p:ZMod (p*q))*v=0} ≃ Fin p where
  toFun v := ⟨v.val.val/q,(Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr v.val.val_lt⟩
  invFun k := ⟨((k.val*q:ℕ):ZMod (p*q)),by
    apply (zmod_kernel_iff p q _).mpr
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right k.isLt (NeZero.pos q))]
    exact dvd_mul_left _ _⟩
  left_inv v := by
    apply Subtype.ext
    simp only
    rw [Nat.div_mul_cancel ((zmod_kernel_iff p q v.val).mp v.property),ZMod.natCast_zmod_val]
  right_inv k := by
    apply Fin.ext
    simp only
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right k.isLt (NeZero.pos q))]
    exact Nat.mul_div_cancel _ (NeZero.pos q)

private lemma kernel_sum (p q : ℕ) [NeZero p] [NeZero q] (L : ZMod (p*q)) :
    (∑ v : ZMod (p*q), if (p:ZMod (p*q))*v=0 then ZMod.stdAddChar (L*v) else 0) =
      if p∣L.val then (p:ℂ) else 0 := by
  classical
  let f (v : ZMod (p*q)) : ℂ := if (p:ZMod (p*q))*v=0 then ZMod.stdAddChar (L*v) else 0
  have hpq : (p:ZMod (p*q))*(q:ZMod (p*q))=0 := by
    rw [← Nat.cast_mul,ZMod.natCast_self]
  by_cases hd : p∣L.val
  · obtain ⟨k,hk⟩ := hd
    have hL : L=(p:ZMod (p*q))*(k:ZMod (p*q)) := by
      rw [← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]
    have hold (v : ZMod (p*q)) (hv : (p:ZMod (p*q))*v=0) :
        ZMod.stdAddChar (L*v)=1 := by
      rw [hL,mul_right_comm,hv,zero_mul,AddChar.map_zero_eq_one]
    have hs : (∑ v : ZMod (p*q), f v)=
        (Fintype.card {v : ZMod (p*q) // (p:ZMod (p*q))*v=0}:ℂ) := by
      dsimp [f]; simp_rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp only [Finset.subtype_univ]
      have hval (v : {v : ZMod (p*q) // (p:ZMod (p*q))*v=0}) : ZMod.stdAddChar (L*v.val)=1 := hold v.val v.property
      simp [hval]
    change (∑ v, f v)=_
    rw [hs,Fintype.card_congr (zmod_kernel_equiv p q),Fintype.card_fin,if_pos ⟨k,hk⟩]
  · have hoff : ZMod.stdAddChar (L*(q:ZMod (p*q))) ≠ 1 := by
      intro h
      have hz : L*(q:ZMod (p*q))=0 := ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm)
      have eq : L*(q:ZMod (p*q))=((q*L.val:ℕ):ZMod (p*q)) := by simp [mul_comm]
      rw [eq,ZMod.natCast_eq_zero_iff] at hz
      have hz2 : q*p ∣ q*L.val := (Nat.mul_comm p q) ▸ hz
      exact hd ((Nat.mul_dvd_mul_iff_left (NeZero.pos q)).mp hz2)
    have shift (v : ZMod (p*q)) :
        f (v+(q:ZMod (p*q)))=ZMod.stdAddChar (L*(q:ZMod (p*q)))*f v := by
      simp only [f,mul_add,hpq,add_zero,AddChar.map_add_eq_mul]
      split <;> simp [mul_comm]
    change (∑ v, f v)=_
    rw [if_neg hd]
    apply eq_zero_of_mul_eq_self_left hoff
    rw [Finset.mul_sum]; simp_rw [← shift]
    exact Equiv.sum_comp (Equiv.addRight (q:ZMod (p*q))) f

/-- Complete Fourier spectrum of a p-deformed nondegenerate polynomial.
The result holds modulo p times q whenever the perturbation is nilpotent. -/
theorem zmod_scaled_spectrum (p q : ℕ) [NeZero p] [NeZero q]
    {A n : ZMod (p*q)} (hA : IsUnit (2*A)) (hn : IsNilpotent n)
    (L B C : ZMod (p*q)) (P : (ZMod (p*q))[X]) :
    ‖∑ x : ZMod (p*q), ZMod.stdAddChar (L*x+C+
      (p:ZMod (p*q))*(A*x^2+B*x+n*P.eval x))‖ =
      if p∣L.val then Real.sqrt (p*q*p:ℕ) else 0 := by
  have h := scaled_spectrum_squared ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar _) hA hn
    (p:ZMod (p*q)) L B C P
  dsimp only at h
  rw [kernel_sum p q L,ZMod.card] at h
  split_ifs with hd
  · rw [if_pos hd] at h
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
    exact_mod_cast h.symm
  · rw [if_neg hd,mul_zero] at h
    have hr : ‖∑ x : ZMod (p*q), ZMod.stdAddChar (L*x+C+
      (p:ZMod (p*q))*(A*x^2+B*x+n*P.eval x))‖^2=0 := by exact_mod_cast h
    exact sq_eq_zero_iff.mp hr

/-- Exact support and size for the Fourier modes arising from higher-degree
cofactors modulo a power of p. -/
theorem prime_power_spectrum (p m : ℕ) [NeZero p]
    (h A B C ℓ : ZMod (p*p^m)) (hA : IsUnit (2*(h*A))) (P : (ZMod (p*p^m))[X]) :
    ‖∑ x : ZMod (p*p^m), ZMod.stdAddChar
        (h*(C+B*x+(p:ZMod (p*p^m))*A*x^2+(p:ZMod (p*p^m))^2*P.eval x)-ℓ*x)‖ =
        if p∣(h*B-ℓ).val then Real.sqrt (p*p^m*p:ℕ) else 0 := by
  have hn : IsNilpotent (p:ZMod (p*p^m)) := by
    refine ⟨m+1,?_⟩
    rw [←Nat.cast_pow,pow_succ',ZMod.natCast_self]
  have main := zmod_scaled_spectrum p (p^m) hA hn (h*B-ℓ) 0 (h*C) (Polynomial.C h*P)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,zero_mul,add_zero] at main
  calc _ = ‖∑ x : ZMod (p*p^m), ZMod.stdAddChar ((h*B-ℓ)*x+h*C+(p:ZMod (p*p^m))*(h*A*x^2+(p:ZMod (p*p^m))*(h*P.eval x)))‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        ring
       _ = _ := main

end OMA.NondegenerateGauss

#print axioms OMA.NondegenerateGauss.zmod_scaled_spectrum
#print axioms OMA.NondegenerateGauss.prime_power_spectrum
