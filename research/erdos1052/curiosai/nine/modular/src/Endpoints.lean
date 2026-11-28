import Mathlib

/-! Exact equations for the final one or two strictly increasing components. -/

namespace OMA.UnitaryEndpoints

theorem one_remaining {A B x : ℕ} (hAB : A < B) (h : A * (x+1) = B*x) :
    (B-A) ∣ A ∧ x = A / (B-A) := by
  have he := Nat.sub_add_cancel hAB.le
  have hx : A = (B-A)*x := by nlinarith only [congrArg (· * x) he, h]
  refine ⟨⟨x,hx⟩, ?_⟩
  conv_rhs => lhs; rw [hx]
  rw [Nat.mul_div_cancel_left _ (by omega)]

theorem two_remaining {A B x y : ℕ} (hA : 0 < A) (hAB : A < B) (hxy : x < y)
    (h : A * (x+1) * (y+1) = B*x*y) :
    ∃ d, 0 < d ∧ d ∣ A*B ∧ d*d < A*B ∧ (B-A) ∣ d+A ∧ x = (d+A)/(B-A) := by
  let C := B-A
  have hC : C+A = B := Nat.sub_add_cancel hAB.le
  have hCp : 0 < C := Nat.sub_pos_of_lt hAB
  have eqn : (C*x)*y = A*(x+y+1) := by
    nlinarith only [h, congrArg (fun v : ℕ => v*x*y) hC]
  have hx : A < C*x := by
    by_contra! hh
    have hle := Nat.mul_le_mul_right y hh
    nlinarith only [hle,eqn, Nat.zero_le (A*x),hA]
  have hCy : C*x < C*y := Nat.mul_lt_mul_of_pos_left hxy hCp
  let d := C*x-A
  let f := C*y-A
  have hd : d+A=C*x := Nat.sub_add_cancel hx.le
  have hf : f+A=C*y := Nat.sub_add_cancel (hx.trans hCy).le
  have hdf : d*f = A*B := by
    have h1 : (d+A)*(f+A) = C*(C*x*y) := by rw [hd,hf]; ring
    have h2 : C*(C*x*y) = C*(A*(x+y+1)) := congrArg (C * ·) eqn
    have h3 : C*(A*(x+y+1)) = A*(d+A)+A*(f+A)+C*A := by rw [hd,hf]; ring
    nlinarith only [h1,h2,h3,congrArg (A * ·) hC]
  have hdp : 0 < d := Nat.sub_pos_of_lt hx
  have hlt : d < f := by omega
  refine ⟨d, hdp, ⟨f,hdf.symm⟩, hdf ▸ Nat.mul_lt_mul_of_pos_left hlt hdp, ⟨x,hd⟩, ?_⟩
  change x = (d+A)/C
  rw [hd,Nat.mul_div_cancel_left _ hCp]

end OMA.UnitaryEndpoints

namespace OMA.UnitaryEndpoints

/-- The denominator of the reduced missing abundancy divides the missing product. -/
theorem reduced_denominator {P Q N D : ℕ} (h : P.Coprime Q) (balance : Q*N=P*D) : Q ∣ D := by
  apply h.symm.dvd_of_dvd_mul_left
  exact ⟨N,balance.symm⟩

/-- The successor of an optional component can only use primes of the missing
numerator or of the other missing components. -/
theorem successor_support {P Q x N D : ℕ} (balance : Q*(x+1)*N=P*x*D) :
    x+1 ∣ P*D := by
  apply (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).dvd_of_dvd_mul_left
  exact ⟨Q*N, by nlinarith only [balance]⟩

end OMA.UnitaryEndpoints
