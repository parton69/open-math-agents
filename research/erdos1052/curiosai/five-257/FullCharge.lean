import FullSource
import ColorArithmetic

/-! The full odd source of 257 determines a positive deficit and its dyadic logarithm. -/
namespace OMA.UnitaryForest
open Finset

theorem full_charge_deficit {e t j : ℕ} (ht : 0<t)
    (lo : sourceOdd e≤2^t*257^j) (hi : 2^t*257^j<2*sourceOdd e) :
    ∃ d, 1≤d ∧ d+j=e ∧ t=(257^d).log2 := by
  have hM := sourceOdd_twice e
  have h2 : 2≤2^t := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) ht
  have h2j := Nat.mul_le_mul_right (257^j) h2
  have hj : j<e := by
    by_contra! h
    have he := Nat.pow_le_pow_right (n:=257) (by decide) h
    have hp : 0<257^j := by positivity
    omega
  let d:=e-j
  have hd : d+j=e := by dsimp [d];omega
  refine ⟨d,by dsimp [d];omega,hd,?_⟩
  have heq : 257^e=257^d*257^j := by rw [←hd,pow_add]
  have hl : 2^t*257^j≤257^d*257^j := by omega
  have hu : 257^d*257^j<2^(t+1)*257^j := by rw [pow_succ];nlinarith only [lo,hM,heq]
  have hp : 0<257^j := by positivity
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_of_mul_le_mul_right hl hp) (Nat.lt_of_mul_lt_mul_right hu)).symm

theorem full_charge_time {P F : Finset ℕ} {a e : ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (hF : F⊆P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    (∏p∈F,(p+1)).factorization 2≤a := by
  let t := (∏p∈F,(p+1)).factorization 2
  have hd : 2^t∣∏p∈P,(p+1) :=
    (Nat.ordProj_dvd _ _).trans (prod_dvd_prod_of_subset F P (fun p : ℕ => p+1) hF)
  have htwo : 2∣1+257^e := ⟨_,(sourceOdd_twice e).symm⟩
  have hh : 2^(t+1)∣(2^a+1)*(1+257^e)*(∏p∈P,(p+1)) := by
    have yy := (mul_dvd_mul htwo hd).mul_left (2^a+1)
    simpa only [←mul_assoc,pow_succ',t] using yy
  rw [bal,mul_assoc] at hh
  have hc : Nat.Coprime 2 (257^e*(∏p∈P,p)) := Nat.Coprime.mul_right
    ((by decide : Nat.Coprime 2 257).pow_right e)
    (Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.mpr ((hP p hp).1.odd_of_ne_two (hP p hp).2))
  have hd' := (hc.pow_left (t+1)).dvd_of_dvd_mul_right hh
  have hle := Nat.le_of_dvd (by positivity : 0<2^(a+1)) hd'
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hle
  omega

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.full_charge_deficit
#print axioms OMA.UnitaryForest.full_charge_time
