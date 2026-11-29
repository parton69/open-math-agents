import Mathlib

/-! A base digit of an integer convolution gives its exact scalar product when the coefficient sums fit. -/
namespace CurioSAI.PackedDual
open Finset Polynomial

theorem digit_sum_range (b : ℕ) (hb : 0 < b) (n : ℕ) (c : ℕ → ℕ)
    (small : ∀ i, c i < b) (k : ℕ) (hk : k < n) :
    (∑ i ∈ range n,c i * b^i) / b^k % b = c k := by
  induction n generalizing c k with
  | zero => omega
  | succ n ih =>
    have step : (∑ i ∈ range (n+1), c i * b^i) =
        c 0 + (∑ i ∈ range n, c (i+1)*b^i)*b := by
      rw [sum_range_succ']
      simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul]
      omega
    rw [step]
    cases k with
    | zero => simp [Nat.add_mod, Nat.mod_eq_of_lt (small 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt (small 0), zero_add]
      exact ih (fun i => c (i+1)) (fun i => small (i+1)) k (by omega)

theorem convolution_digit (p q : ℕ[X]) (b k : ℕ) (hb : 0 < b)
    (small : ∀ i, (p*q).coeff i < b) :
    (p.eval b * q.eval b) / b^k % b = ∑ i ∈ range (k+1), p.coeff i * q.coeff (k-i) := by
  let n := max (k+1) ((p*q).natDegree+1)
  have deg : (p*q).natDegree<n := by dsimp [n];omega
  have ind : k<n := by dsimp [n];omega
  rw [← eval_mul, eval_eq_sum_range' deg, digit_sum_range b hb n _ small k ind,
    coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end CurioSAI.PackedDual
#print axioms CurioSAI.PackedDual.convolution_digit
