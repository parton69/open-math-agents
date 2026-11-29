import DilatedWindow

namespace CurioSAI.FactorialTransfer
open Finset

def window (m k : ℕ) : ℕ := ∏ j ∈ Icc 1 k, (m+j)

theorem factorial_mul_window (m k : ℕ) :
    m.factorial * window m k = (m+k).factorial := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    have step : window m (k+1) = window m k * (m+(k+1)) := by
      unfold window
      rw [prod_Icc_succ_top (show 1 ≤ k+1 by omega)]
    rw [step, ← Nat.mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    ring

theorem factorial_square (m k : ℕ) :
    (m+k).factorial^2 ∣ (2*m).factorial ↔ (window m k)^2 ∣ m.centralBinom := by
  have c : m.factorial^2*m.centralBinom = (2*m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have e := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [two_mul]
    convert e using 1
    ring
  rw [← c, ← factorial_mul_window, mul_pow]
  exact Nat.mul_dvd_mul_iff_left (pow_pos (Nat.factorial_pos m) 2)

theorem window_desc (m k : ℕ) : window m k = (m+k).descFactorial k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
  rw [factorial_mul_window]
  simpa using (Nat.factorial_mul_descFactorial (n:=m+k) (k:=k) (by omega)).symm

/-- At primes larger than twice the length, the squared forward test is exactly
the ordinary descending test at the upper endpoint. -/
theorem large_prime_comparison {m k p : ℕ} (hm : 0 < m) (hp : 2 * k < p) :
    ((window m k)^2).factorization p ≤ m.centralBinom.factorization p ↔
    ((m+k).descFactorial k).factorization p ≤ (m+k).centralBinom.factorization p := by
  let S := Icc 1 k
  have hs : ∀ j ∈ S, j ≤ k := by
    intro j hj; exact (mem_Icc.mp hj).2
  have lo := OMA.DilatedWindow.product_primewise_iff
    (a:=m) (r:=0) (D:=k) (p:=p) S (fun _ => 1) hm (Nat.zero_le _) hs hp
  have hi := OMA.DilatedWindow.product_primewise_iff
    (a:=m) (r:=k) (D:=k) (p:=p) S (fun _ => 1) hm (le_refl _) hs hp
  have L : (∏ j ∈ S, (m+j)^(1+if 0 < j then 1 else 0)) = (window m k)^2 := by
    rw [window, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [if_pos (show 0 < j by omega)]
  have U : (∏ j ∈ S, (m+j)^(1+if k < j then 1 else 0)) = (m+k).descFactorial k := by
    rw [← window_desc]; unfold window
    apply Finset.prod_congr rfl
    intro j hj; simp [Nat.not_lt.mpr (hs j hj)]
  rw [L, Nat.add_zero] at lo
  rw [U] at hi
  exact lo.trans hi.symm

end CurioSAI.FactorialTransfer

#print axioms CurioSAI.FactorialTransfer.factorial_square
#print axioms CurioSAI.FactorialTransfer.large_prime_comparison
