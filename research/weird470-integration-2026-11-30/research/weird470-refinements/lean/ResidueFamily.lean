/-
A parameter extension of the constructive residue family.
Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro), 2026-11-30.
This reuses the residue certificate and divisor decomposition in Construction,
with their existing attribution. The extra parameter z generalizes z = 1.
Apache-2.0.
-/
import Construction

namespace WeirdAbundance.ResidueFamily

open WeirdAbundance WeirdAbundance.Construction

set_option maxHeartbeats 1000000

/-- The residue construction allows every positive offset z with r+z≤t.
The original construction is the special case z=1. -/
theorem parameter_family (M d t r z : ℤ)
    (hM : 3 ≤ M) (hr : 1 ≤ r) (hz : 1 ≤ z) (hrzt : r + z ≤ t)
    (hMrel : M = t * d + (t + 1) * r + z)
    (hgap : (t + 1) * r + z < d) :
    let p := M + d
    let q := t * p + t + 1
    let E := M * (p + 1) - d * q
    2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ BlockFree M p q E := by
  let p := M + d
  let q := t * p + t + 1
  let E := M * (p + 1) - d * q
  let e := d - (t + 1) * r - z
  let A := (t + 1) * r + z
  change 2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ BlockFree M p q E
  have ht : 2 ≤ t := by omega
  have hd : 2 ≤ d := by
    have hx : 0 ≤ (t + 1) * r := by positivity
    omega
  have hdM : d < M := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) (show 0 ≤ d by omega)
    have hy : 0 ≤ (t + 1) * r := by positivity
    nlinarith only [hMrel, hx, hy, hz]
  have hp0 : 0 < p := by dsimp [p]; omega
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hpq : p < q := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) hp0.le
    dsimp [q]
    nlinarith only [hx, ht]
  have he : 0 < e := by dsimp [e]; omega
  have hEeq : E + e = A * p := by
    dsimp [E, q, p, e, A]
    rw [hMrel]
    ring
  have hend : e + r * (t + 1) < d := by dsimp [e]; nlinarith
  have hupper : E < (r + 1) * q := by
    have hx := mul_nonpos_of_nonpos_of_nonneg (show r + z - t ≤ 0 by omega) hp0.le
    have hy : 0 ≤ (r + 1) * (t + 1) := by positivity
    dsimp [A] at hEeq
    dsimp [q]
    nlinarith only [hEeq, he, hx, hy]
  have hEr : E - r * q = (r + z) * p - d + z := by
    dsimp [A, e] at hEeq
    dsimp [q]
    nlinarith only [hEeq]
  have hEq : q ≤ E := by
    have hx := mul_le_mul_of_nonneg_right (show 1 ≤ r + z by omega) hp0.le
    have hpD : d < p := by dsimp [p]; omega
    have hy := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hq0.le
    nlinarith only [hEr, hx, hpD, hy, hz]
  refine ⟨hd, hdM, hpq, hEq, ?_⟩
  exact residue_certificate M d p q E r t (t + 1) e A rfl hp0 hq0
    (by omega) (by omega) he hend (by dsimp [q]; ring) hEeq hupper

/-- A primitive weird number from the extended residue parameters, conditional
only on primality of its two specified odd factors. -/
theorem primitive_weird_of_parameters (k p q : ℕ) (d t r z : ℤ)
    (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hrzt : r + z ≤ t)
    (hMrel : (2 : ℤ) ^ (k + 1) - 1 = t * d + (t + 1) * r + z)
    (hgap : (t + 1) * r + z < d)
    (hpd : (p : ℤ) = (2 : ℤ) ^ (k + 1) - 1 + d)
    (hqd : (q : ℤ) = t * p + t + 1) :
    (2 ^ k * p * q).Weird ∧
      ∀ a ∈ (2 ^ k * p * q).properDivisors, ¬ a.Weird := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  have hM : 3 ≤ M := by
    have hh : (4 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := calc
      4 = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [M]
    omega
  have hparam := parameter_family M d t r z hM hr hz hrzt hMrel hgap
  dsimp only at hparam
  have hpM : (p : ℤ) = M + d := hpd
  rw [← hpM, ← hqd] at hparam
  rcases hparam with ⟨hd, _, hpqZ, hEq, hfree⟩
  have hpq : p < q := by exact_mod_cast hpqZ
  have hp2 : p ≠ 2 := by
    intro h
    simp only [h, Nat.cast_ofNat] at hpM
    omega
  have hq2 : q ≠ 2 := by
    intro h
    have hpmin : 2 ≤ p := hp.two_le
    omega
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  exact primitive_weird_of_block_free k p q hk hp hq hp2 hq2 hpq d
    (M * ((p : ℤ) + 1) - d * (q : ℤ)) hd hpd rfl (by omega) hfree

/-- A known weird number that is covered with z=2, beyond the z=1 family.
This certifies expanded coverage of the criterion, not discovery of a new number. -/
theorem extended_example : (2 ^ 9 * 1277 * 5113).Weird ∧
    ∀ a ∈ (2 ^ 9 * 1277 * 5113).properDivisors, ¬ a.Weird := by
  apply primitive_weird_of_parameters 9 1277 5113 254 4 1 2 <;> norm_num

end WeirdAbundance.ResidueFamily
