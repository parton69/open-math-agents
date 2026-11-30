/-
A residue family with a genuine power-of-two core and abundance of order M^(5/3).
Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro), 2026-11-30.
The construction specializes the residue certificate developed in Construction.
Primality remains an explicit hypothesis in the general family.
Apache-2.0.
-/
import Construction

namespace WeirdAbundance.DyadicFamily

open WeirdAbundance WeirdAbundance.Construction

set_option maxHeartbeats 1000000

def core (x : ℤ) : ℤ := x ^ 3 - 1
def offset (x : ℤ) : ℤ := x ^ 2 - 4 * x + 34
def first (x : ℤ) : ℤ := core x + offset x
def second (x : ℤ) : ℤ := (x + 3) * first x + (x + 3) + 1
def excess (x : ℤ) : ℤ := core x * (first x + 1) - offset x * second x

theorem first_formula (x : ℤ) : first x = x ^ 3 + x ^ 2 - 4 * x + 33 := by
  dsimp [first, core, offset]
  ring

theorem second_formula (x : ℤ) : second x = x ^ 4 + 4 * x ^ 3 - x ^ 2 + 22 * x + 103 := by
  dsimp [second, first, core, offset]
  ring

theorem excess_formula (x : ℤ) :
    excess x = x ^ 5 - 21 * x ^ 4 - 129 * x ^ 3 + 18 * x ^ 2 - 332 * x - 3536 := by
  dsimp [excess, second, first, core, offset]
  ring

theorem core_power_two (m : ℕ) : core ((2 : ℤ) ^ m) = 2 ^ (3 * m) - 1 := by
  dsimp [core]
  rw [← pow_mul]
  congr 2
  omega

theorem admissible (x : ℤ) (hx : 32 ≤ x) :
    2 ≤ offset x ∧ offset x < core x ∧ first x < second x ∧
      second x ≤ excess x ∧ BlockFree (core x) (first x) (second x) (excess x) := by
  have hM : 3 ≤ core x := by
    have hx0 : 0 ≤ x - 32 := by omega
    have hpoly : 0 ≤ (x - 32) * (x ^ 2 + 32 * x + 1024) := by positivity
    dsimp [core]
    nlinarith only [hpoly]
  have hr : 1 ≤ x - 26 := by omega
  have hrt : x - 26 < x + 3 := by omega
  have hMrel : core x = (x + 3) * (offset x + (x - 26)) + (x - 26) + 1 := by
    dsimp [core, offset]
    ring
  have hgap : ((x + 3) + 1) * (x - 26) + 1 < offset x := by
    dsimp [offset]
    nlinarith only [hx]
  exact positive_parameter_family (core x) (offset x) (x + 3) (x - 26)
    hM hr hrt hMrel hgap

/-- The family has a genuine binary core when x=2^m; prime factors remain
explicit hypotheses. No assertion of infinitely many prime pairs is made. -/
theorem primitive_weird_of_primes (m p q : ℕ) (hm : 5 ≤ m)
    (hp : p.Prime) (hq : q.Prime)
    (hpd : (p : ℤ) = first ((2 : ℤ) ^ m))
    (hqd : (q : ℤ) = second ((2 : ℤ) ^ m)) :
    (2 ^ (3 * m - 1) * p * q).Weird ∧
      ∀ a ∈ (2 ^ (3 * m - 1) * p * q).properDivisors, ¬ a.Weird := by
  let x : ℤ := 2 ^ m
  have hx : 32 ≤ x := by
    dsimp [x]
    calc (32 : ℤ) = 2 ^ 5 := by norm_num
         _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hbinary : (2 : ℤ) ^ (3 * m - 1 + 1) - 1 = core x := by
    rw [show 3 * m - 1 + 1 = 3 * m by omega]
    exact (core_power_two m).symm
  apply primitive_weird_of_residue_parameters (3 * m - 1) p q
    (offset x) (x + 3) (x - 26) (by omega) hp hq (by omega) (by omega)
  · rw [hbinary]
    dsimp [core, offset]
    ring
  · dsimp [offset]
    nlinarith only [hx]
  · rw [hbinary]
    exact hpd
  · rw [hpd]
    exact hqd

/-- Explicit two-sided fifth-degree bounds suffice to establish the growth
scale of the arithmetic family. -/
theorem fifth_degree_bounds (x : ℤ) (hx : 64 ≤ x) :
    x ^ 5 < 2 * excess x ∧ excess x < x ^ 5 := by
  have hx64 : 0 ≤ x - 64 := by omega
  have hx32 : 0 ≤ x - 32 := by omega
  have hlo : 0 < (x - 64) ^ 5 + 278 * (x - 64) ^ 4 + 29950 * (x - 64) ^ 3 +
      1539748 * (x - 64) ^ 2 + 36679528 * (x - 64) + 301563488 := by positivity
  have hhi : 0 < 21 * (x - 32) ^ 4 + 2817 * (x - 32) ^ 3 +
      141390 * (x - 32) ^ 2 + 3147980 * (x - 32) + 26242896 := by positivity
  have hE := excess_formula x
  constructor <;> nlinarith only [hlo, hhi, hE]

/-- The exponent 5/3 cannot be lowered in the block-free arithmetic model,
even when the core is restricted to 2^(3m)-1. Primality is not asserted here. -/
theorem cubic_lower_bound (x : ℤ) (hx : 64 ≤ x) :
    (core x) ^ 5 < 8 * (excess x) ^ 3 := by
  have hlo := (fifth_degree_bounds x hx).1
  have hx0 : 0 ≤ x := by omega
  have hpow := pow_lt_pow_left₀ hlo (show 0 ≤ x ^ 5 by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have hcore : 0 ≤ core x := by
    have hparam := admissible x (by omega)
    omega
  have hsmall : core x < x ^ 3 := by dsimp [core]; omega
  have hcorepow := pow_lt_pow_left₀ hsmall hcore (by norm_num : (5 : ℕ) ≠ 0)
  nlinarith only [hpow, hcorepow]

end WeirdAbundance.DyadicFamily
