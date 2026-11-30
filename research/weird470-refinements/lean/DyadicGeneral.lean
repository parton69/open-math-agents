/-
A variable-parameter extension of the dyadic residue construction.
Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro), 2026-11-30.
This specializes the same residue certificate as Construction and DyadicFamily.
All primality conditions are explicit; no infinitude of prime pairs is asserted.
Apache-2.0.
-/
import DyadicFamily

namespace WeirdAbundance.DyadicGeneral

open WeirdAbundance WeirdAbundance.Construction

set_option maxHeartbeats 1000000

def offset (x c : ℤ) : ℤ := x ^ 2 - (c + 1) * x + c ^ 3 + c ^ 2 - c + 1
def first (x c : ℤ) : ℤ := DyadicFamily.core x + offset x c
def second (x c : ℤ) : ℤ := (x + c) * first x c + (x + c) + 1
def excess (x c : ℤ) : ℤ :=
  DyadicFamily.core x * (first x c + 1) - offset x c * second x c

theorem core_identity (x c : ℤ) :
    DyadicFamily.core x =
      (x + c) * (offset x c + (x + c - c ^ 3 - 2)) + (x + c - c ^ 3 - 2) + 1 := by
  dsimp [DyadicFamily.core, offset]
  ring

theorem residue_identity (x c : ℤ) :
    offset x c - ((x + c) + 1) * (x + c - c ^ 3 - 2) - 1 =
      (c ^ 3 - 3 * c) * x + c ^ 4 + 2 * c ^ 3 + 2 := by
  dsimp [offset]
  ring

private theorem x_lower_bound (x c : ℤ) (hc : 3 ≤ c)
    (hx : c ^ 3 - c + 3 ≤ x) : 27 ≤ x := by
  have hc0 : 0 ≤ c - 3 := by omega
  have hpoly : 0 ≤ (c - 3) * (c ^ 2 + 3 * c + 8) := by positivity
  nlinarith only [hpoly, hx]

private theorem residue_gap (x c : ℤ) (hc : 3 ≤ c)
    (hx : c ^ 3 - c + 3 ≤ x) :
    ((x + c) + 1) * (x + c - c ^ 3 - 2) + 1 < offset x c := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) (x_lower_bound x c hc hx)
  have hc0 : 0 ≤ c := by omega
  have hcoef : 0 ≤ c ^ 3 - 3 * c := by
    have hh : 0 ≤ c * (c ^ 2 - 3) :=
      mul_nonneg hc0 (by nlinarith only [hc, sq_nonneg (c - 3)])
    nlinarith only [hh]
  have hpos : 0 < (c ^ 3 - 3 * c) * x + c ^ 4 + 2 * c ^ 3 + 2 := by positivity
  have hi := residue_identity x c
  omega

/-- Every admissible c supplies an arithmetic block-free certificate with the
same cubic core. The c=3 specialization is DyadicFamily. -/
theorem admissible (x c : ℤ) (hc : 3 ≤ c) (hx : c ^ 3 - c + 3 ≤ x) :
    2 ≤ offset x c ∧ offset x c < DyadicFamily.core x ∧ first x c < second x c ∧
      second x c ≤ excess x c ∧
        BlockFree (DyadicFamily.core x) (first x c) (second x c) (excess x c) := by
  have hx27 := x_lower_bound x c hc hx
  have hM : 3 ≤ DyadicFamily.core x := by
    have hx0 : 0 ≤ x - 4 := by omega
    have hpoly : 0 ≤ (x - 4) * (x ^ 2 + 4 * x + 16) := by positivity
    dsimp [DyadicFamily.core]
    nlinarith only [hpoly]
  have hr : 1 ≤ x + c - c ^ 3 - 2 := by omega
  have hrt : x + c - c ^ 3 - 2 < x + c := by
    have : 0 ≤ c ^ 3 := by positivity
    omega
  exact positive_parameter_family (DyadicFamily.core x) (offset x c)
    (x + c) (x + c - c ^ 3 - 2) hM hr hrt
    (core_identity x c) (residue_gap x c hc hx)

/-- A variable-parameter dyadic construction of primitive weird numbers,
conditional only on primality of its two stated factors. -/
theorem primitive_weird_of_primes (m p q : ℕ) (c : ℤ) (hm : 5 ≤ m)
    (hc : 3 ≤ c) (hx : c ^ 3 - c + 3 ≤ (2 : ℤ) ^ m)
    (hp : p.Prime) (hq : q.Prime)
    (hpd : (p : ℤ) = first ((2 : ℤ) ^ m) c)
    (hqd : (q : ℤ) = second ((2 : ℤ) ^ m) c) :
    (2 ^ (3 * m - 1) * p * q).Weird ∧
      ∀ a ∈ (2 ^ (3 * m - 1) * p * q).properDivisors, ¬ a.Weird := by
  let x : ℤ := 2 ^ m
  have hbinary : (2 : ℤ) ^ (3 * m - 1 + 1) - 1 = DyadicFamily.core x := by
    rw [show 3 * m - 1 + 1 = 3 * m by omega]
    exact (DyadicFamily.core_power_two m).symm
  have hr : 1 ≤ x + c - c ^ 3 - 2 := by dsimp [x]; omega
  have hrt : x + c - c ^ 3 - 2 < x + c := by
    have : 0 ≤ c ^ 3 := by positivity
    omega
  apply primitive_weird_of_residue_parameters (3 * m - 1) p q
    (offset x c) (x + c) (x + c - c ^ 3 - 2) (by omega) hp hq hr hrt
  · rw [hbinary]
    exact core_identity x c
  · exact residue_gap x c hc hx
  · rw [hbinary]
    exact hpd
  · rw [hpd]
    exact hqd

end WeirdAbundance.DyadicGeneral
