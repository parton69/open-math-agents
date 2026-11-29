import Mathlib

/-! Finite pointwise inequalities behind the consecutive missing-divisor bounds. -/

namespace OMA.WindowVariation

/-- Positive variation of a moving sum is paid by its mean and its two
negative pieces. The counts c and d may be arbitrarily large. -/
theorem shifted_defect {c d H : ℕ} {x y : ℤ}
    (hshift : (c:ℤ) - d = x - y) (hx : -(H:ℤ) ≤ x) (hy : -(H:ℤ) ≤ y) :
    max ((c:ℤ)-d) 0 ≤ x + (if x < 0 then (H:ℤ) else 0) +
      (if y < 0 then (H:ℤ) else 0) := by
  split_ifs <;> omega

/-- Each end with two failures and no giant has at least two medium
failures. The product gives a stronger joint upper bound for two heavy ends. -/
theorem simultaneous_heavy {a b : ℕ} (giant₁ giant₂ : Bool)
    (ha : (if giant₁ then 1 else 2) ≤ a) (hb : (if giant₂ then 1 else 2) ≤ b) :
    3 ≤ a*b + (if giant₁ then 1 else 0) + (if giant₂ then 1 else 0) := by
  cases giant₁ <;> cases giant₂ <;> simp at * <;> nlinarith

/-- Two distinct unit threshold crossings are bounded by the whole
positive difference of two integer-valued local deficit counts. -/
theorem two_thresholds (c d : ℕ) :
    (if 1 ≤ c ∧ d < 1 then 1 else 0) + (if 2 ≤ c ∧ d < 2 then 1 else 0) ≤ c-d := by
  split_ifs <;> omega

/-- Binomial third moment bounds the excess over a second missing prime. -/
theorem tail_three (n : ℕ) : n-2 ≤ n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < 2
    · omega
    · have hpos : 0 < n.choose 2 := Nat.choose_pos (by omega)
      rw [Nat.choose_succ_succ]
      change n+1-2 ≤ n.choose 2 + n.choose 3
      omega

end OMA.WindowVariation

#print axioms OMA.WindowVariation.shifted_defect
#print axioms OMA.WindowVariation.simultaneous_heavy
#print axioms OMA.WindowVariation.two_thresholds
#print axioms OMA.WindowVariation.tail_three
