import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Odd dyadic square-root scales

There are arbitrarily large dyadic squares `4^j` whose scaled integer square
root `floor(sqrt(4^j/6))` is odd. This elementary fact supplies the parity
slack needed at the endpoint `6 gap^2 ≤ p` in Melfi's prime-pair construction.

The proof uses integer square roots only. If all later roots were even,
the elementary doubling inequalities would force exact doubling forever.
The positive integer defect `4^j - 6 K^2` would then grow quadratically,
whereas the square-root rounding error permits only linear growth.
-/

namespace WeirdResearchEndpoint

lemma six_sqrt_bounds (x : ℕ) :
    6 * (Nat.sqrt (x / 6)) ^ 2 ≤ x ∧
      x < 6 * (Nat.sqrt (x / 6) + 1) ^ 2 := by
  have hlo := Nat.sqrt_le (x / 6)
  have hhi := Nat.lt_succ_sqrt (x / 6)
  have hmod := Nat.mod_lt x (by decide : 0 < 6)
  have hsplit := Nat.mod_add_div x 6
  constructor
  · calc
      6 * (Nat.sqrt (x / 6)) ^ 2 = 6 * (Nat.sqrt (x / 6) * Nat.sqrt (x / 6)) := by ring
      _ ≤ 6 * (x / 6) := Nat.mul_le_mul_left 6 hlo
      _ ≤ x := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self x 6
  · nlinarith

/-- Purely arithmetic endpoint input, with no hypothesis about primes. -/
theorem unbounded_odd_dyadic_scales :
    ∀ B : ℕ, ∃ j K : ℕ,
      B ≤ j ∧ Odd K ∧ 6 * K ^ 2 ≤ 4 ^ j ∧ 4 ^ j < 6 * (K + 1) ^ 2 := by
  intro B
  classical
  let K : ℕ → ℕ := fun j => Nat.sqrt (4 ^ j / 6)
  have bounds (j : ℕ) : 6 * (K j) ^ 2 ≤ 4 ^ j ∧
      4 ^ j < 6 * (K j + 1) ^ 2 := six_sqrt_bounds (4 ^ j)
  by_contra none
  have even_late (j : ℕ) (hj : B ≤ j) : Even (K j) := by
    rcases Nat.even_or_odd (K j) with he | ho
    · exact he
    · exact (none ⟨j, K j, hj, ho, (bounds j).1, (bounds j).2⟩).elim
  have double (j : ℕ) (hj : B ≤ j) : K (j + 1) = 2 * K j := by
    obtain ⟨hlo, hhi⟩ := bounds j
    obtain ⟨hnlo, hnhi⟩ := bounds (j + 1)
    rw [pow_succ 4 j] at hnlo hnhi
    have lower : 2 * K j ≤ K (j + 1) := by
      by_contra! h
      have hs := Nat.pow_le_pow_left (show K (j + 1) + 1 ≤ 2 * K j by omega) 2
      nlinarith
    have upper : K (j + 1) < 2 * K j + 2 := by
      by_contra! h
      have hs := Nat.pow_le_pow_left h 2
      nlinarith
    obtain ⟨r, hr⟩ := even_late (j + 1) (by omega)
    omega
  have growth (t : ℕ) : K (B + t) = 2 ^ t * K B := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show B + (t + 1) = (B + t) + 1 by omega, double (B + t) (by omega), ih]
      rw [pow_succ]
      ring
  have strict : 6 * (K B) ^ 2 < 4 ^ B := by
    have hle := (bounds B).1
    have hne : 6 * (K B) ^ 2 ≠ 4 ^ B := by
      intro heq
      have h := congrArg (fun n : ℕ => n % 3) heq
      norm_num [Nat.mul_mod, Nat.pow_mod] at h
    omega
  let t := 12 * K B + 6
  let L := 2 ^ t
  have hL : 12 * K B + 6 < L := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hfour : 4 ^ t = L ^ 2 := by
    dsimp [L]
    calc
      4 ^ t = ((2 : ℕ) ^ 2) ^ t := by norm_num
      _ = (2 ^ t) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul]
  have htop := (bounds (B + t)).2
  rw [pow_add, growth, hfour] at htop
  change 4 ^ B * L ^ 2 < 6 * (L * K B + 1) ^ 2 at htop
  have hdefect := Nat.mul_le_mul_right (L ^ 2)
    (show 6 * (K B) ^ 2 + 1 ≤ 4 ^ B by omega)
  have hlarge := Nat.mul_le_mul_left L (show 12 * K B + 6 ≤ L by omega)
  nlinarith

#print axioms unbounded_odd_dyadic_scales

end WeirdResearchEndpoint
