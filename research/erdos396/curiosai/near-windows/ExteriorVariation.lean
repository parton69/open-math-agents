import Mathlib

namespace OMA.ExteriorVariation

/-- The cubic correction needed to recover absolute variation from the
square variation of nonnegative integer failure counts. -/
theorem square_le_abs_triple (a b : ℕ) :
    (a:ℤ)^2 - 2*a*b + b^2 ≤ 2*|(a:ℤ)-b| + 3*(a.choose 3) + 3*(b.choose 3) := by
  suffices h : ∀ u v : ℕ, v ≤ u → ((u:ℤ)-v)^2 ≤ 2*((u:ℤ)-v)+3*(u.choose 3) by
    rcases le_total b a with hab | hba
    · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ a-b)]
      nlinarith [h a b hab, (show (0:ℤ) ≤ b.choose 3 by positivity)]
    · rw [abs_of_nonpos (by omega : (a:ℤ)-b ≤ 0)]
      nlinarith [h b a hba, (show (0:ℤ) ≤ a.choose 3 by positivity)]
  intro u v hvu
  let d := u-v
  have ed : (d:ℤ) = (u:ℤ)-v := Int.ofNat_sub hvu
  have hd : d ≤ u := Nat.sub_le ..
  have he : 3*d.choose 3 ≤ 3*u.choose 3 := Nat.mul_le_mul_left _ (Nat.choose_le_choose 3 hd)
  have hsmall : (d:ℤ)^2 ≤ 2*d+3*d.choose 3 := by
    by_cases h2 : d ≤ 2
    · interval_cases d <;> norm_num [Nat.choose]
    · obtain ⟨k,hk⟩ : ∃ k, d=k+3 := ⟨d-3, by omega⟩
      have hc : 6*(k+3).choose 3 = (k+3)*(k+2)*(k+1) := by
        have ht := Nat.descFactorial_eq_factorial_mul_choose (k+3) 3
        simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm,
          Nat.mul_assoc] using ht.symm
      rw [hk]
      have c : (6:ℤ)*((k+3).choose 3:ℕ) = ((k:ℤ)+3)*(k+2)*(k+1) := by exact_mod_cast hc
      push_cast
      nlinarith [mul_nonneg (show (0:ℤ)≤k by positivity)
        (show (0:ℤ)≤((k:ℤ)+1)*((k:ℤ)+3) by positivity)]
  rw [←ed]
  exact hsmall.trans (by exact_mod_cast (show 2*d+3*d.choose 3 ≤ 2*d+3*u.choose 3 by omega))

end OMA.ExteriorVariation

#print axioms OMA.ExteriorVariation.square_le_abs_triple
