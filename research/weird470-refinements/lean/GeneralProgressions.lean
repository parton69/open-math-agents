/-
Prime-free intervals after powers of two and consequent abundance bounds.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The factorial/Euler construction is elementary and is not claimed as new.
Its use with the newly proved abundance dichotomy gives an explicit family
of necessary abundance estimates for weird numbers.
-/
import Stability
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorial.Basic

namespace WeirdAbundance.GeneralProgressions

set_option maxHeartbeats 200000

/-- The usual Euler congruence, proved through the finite unit group so that
this file need not import the larger finite-field development. -/
private theorem euler_congruence {x m : ℕ} (hm : 0 < m) (h : x.Coprime m) :
    Nat.ModEq m (x ^ m.totient) 1 := by
  let : NeZero m := ⟨ne_of_gt hm⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime x h
  have hu : u ^ m.totient = 1 := by
    rw [← ZMod.card_units_eq_totient, pow_card_eq_one]
  have hv := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hu
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val,
    Units.val_one, u, ZMod.coe_unitOfCoprime] using hv

/-- The factorial exponent is a common multiple of the relevant totients. -/
theorem factorial_power_one (R j : ℕ) (hj : j ≤ R) (hodd : Odd j) :
    Nat.ModEq (j + 4) (2 ^ (R + 4).factorial) 1 := by
  have hmododd : Odd (j + 4) := by
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a + 2, by omega⟩
  have heuler := euler_congruence (by omega : 0 < j + 4) hmododd.coprime_two_left
  have htotpos : 0 < (j + 4).totient := Nat.totient_pos.mpr (by omega)
  have htotle : (j + 4).totient ≤ R + 4 :=
    (Nat.totient_le (j + 4)).trans (by omega)
  obtain ⟨u, hu⟩ := Nat.dvd_factorial htotpos htotle
  rw [hu, pow_mul]
  simpa only [one_pow] using heuler.pow u

/-- Every offset up to R is composite after these powers of two.
The progression uses t+1 to avoid the exceptional initial power 2^2. -/
theorem no_prime_offset (R t j : ℕ) (hj : j ≤ R) :
    ¬ (2 ^ ((R + 4).factorial * (t + 1) + 2) + j).Prime := by
  let L : ℕ := (R + 4).factorial
  let T : ℕ := 2 ^ (L * (t + 1) + 2)
  have hL : 0 < L := Nat.factorial_pos _
  have hT : 4 < T := by
    have hN : 3 ≤ L * (t + 1) + 2 := by
      have hh : L ≤ L * (t + 1) := Nat.le_mul_of_pos_right L (by omega)
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hN
    change 4 < 2 ^ (L * (t + 1) + 2)
    norm_num at hpow
    omega
  have hTeven : Even T := by
    dsimp [T]
    rw [pow_add]
    exact even_two.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0) |>.mul_left _
  change ¬ (T + j).Prime
  intro hp
  rcases Nat.even_or_odd j with heven | hodd
  · have hd : 2 ∣ T + j := (hTeven.add heven).two_dvd
    have hh := (Nat.dvd_prime hp).mp hd
    rcases hh with hh | hh
    · omega
    · omega
  · have hpow := factorial_power_one R j hj hodd
    have hTmod : Nat.ModEq (j + 4) T 4 := by
      dsimp [T, L]
      rw [pow_add, pow_mul]
      simpa only [one_pow, one_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
        using (hpow.pow (t + 1)).mul_right 4
    have hsum : Nat.ModEq (j + 4) (T + j) (j + 4) := by
      simpa only [Nat.add_comm 4 j] using hTmod.add_right j
    have hd : j + 4 ∣ T + j := (hsum.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · omega
    · omega

/-- There is no prime in the entire closed interval [2^N,2^N+R]. -/
theorem prime_gap (R t p : ℕ) (hp : p.Prime)
    (hbelow : 2 ^ ((R + 4).factorial * (t + 1) + 2) ≤ p) :
    2 ^ ((R + 4).factorial * (t + 1) + 2) + R < p := by
  by_contra hn
  let T : ℕ := 2 ^ ((R + 4).factorial * (t + 1) + 2)
  have hj : p - T ≤ R := by
    change T ≤ p at hbelow
    change ¬ T + R < p at hn
    omega
  have hh := no_prime_offset R t (p - T) hj
  have heq : T + (p - T) = p := Nat.add_sub_of_le hbelow
  change ¬ (T + (p - T)).Prime at hh
  apply hh
  rwa [heq]

open Finset

/-- For any desired reciprocal coefficient 1/r, an explicit arithmetic
progression of exponents eventually gives the corresponding necessary bound.
This does not assert that any weird number exists on the progression. -/
theorem weird_abundance_reciprocal (r t p q : ℕ) (hr : 1 ≤ r)
    (ht : 64 * r ^ 3 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q)
    (hw : (2 ^ ((r + 4).factorial * (t + 1) + 1) * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ ((r + 4).factorial * (t + 1) + 2) - 1
    let E : ℤ :=
      (∑ x ∈ (2 ^ ((r + 4).factorial * (t + 1) + 1) * p * q).divisors,
        (x : ℤ)) -
      2 * ((2 ^ ((r + 4).factorial * (t + 1) + 1) * p * q : ℕ) : ℤ)
    (r : ℤ) * E < M * (M + r) := by
  let L : ℕ := (r + 4).factorial
  let k : ℕ := L * (t + 1) + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hp2 : p ≠ 2 := by
    intro hh
    obtain ⟨u, hu⟩ := hpodd
    omega
  have hlower := weird_small_prime_lower hp hq hp2 hw
  have hlower' : 2 ^ ((r + 4).factorial * (t + 1) + 2) ≤ p := by
    simpa only [Nat.add_assoc] using hlower
  have hoff := prime_gap r t p hp hlower'
  have hoff' : (2 : ℤ) ^ ((r + 4).factorial * (t + 1) + 2) + r < (p : ℤ) := by
    exact_mod_cast hoff
  have hscaleN : 64 * r ^ 3 + 1 < 2 ^ (L * (t + 1) + 2) := by
    have hL : 1 ≤ L := Nat.factorial_pos _
    have hmul : t + 1 ≤ L * (t + 1) := Nat.le_mul_of_pos_left _ hL
    have hN : 64 * r ^ 3 + 1 ≤ L * (t + 1) + 2 := by omega
    exact lt_of_le_of_lt hN Nat.lt_two_pow_self
  have hscaleZ : (64 : ℤ) * (r : ℤ) ^ 3 + 1 <
      (2 : ℤ) ^ (L * (t + 1) + 2) := by exact_mod_cast hscaleN
  have hb := Stability.weird_tail_bound k p q hk hp hq hpodd hqodd hpq hw
    (r : ℤ) (by exact_mod_cast hr)
    (by dsimp [k]; simpa only [Nat.add_assoc] using (show
      (64 : ℤ) * (r : ℤ) ^ 3 < (2 : ℤ) ^ (L * (t + 1) + 2) - 1 by omega))
    (by
      change (r : ℤ) ≤ (p : ℤ) -
        ((2 : ℤ) ^ ((r + 4).factorial * (t + 1) + 2) - 1) + 1
      omega)
  simpa only [k, L, Nat.add_assoc] using hb

/-- Every positive reciprocal quadratic coefficient is valid on an explicit
infinite arithmetic progression of binary exponents. This is uniformly
conditional on weirdness, and asserts no weird-number existence. -/
theorem weird_abundance_arbitrarily_small (r t p q : ℕ) (hr : 1 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q)
    (hw : (2 ^ ((2 * r + 4).factorial *
      (t + 64 * (2 * r) ^ 3 + 1) + 1) * p * q).Weird) :
    let N : ℕ := (2 * r + 4).factorial * (t + 64 * (2 * r) ^ 3 + 1) + 2
    let M : ℤ := (2 : ℤ) ^ N - 1
    let E : ℤ :=
      (∑ x ∈ (2 ^ ((2 * r + 4).factorial *
        (t + 64 * (2 * r) ^ 3 + 1) + 1) * p * q).divisors, ((x : ℕ) : ℤ)) -
      2 * ((2 ^ ((2 * r + 4).factorial *
        (t + 64 * (2 * r) ^ 3 + 1) + 1) * p * q : ℕ) : ℤ)
    (r : ℤ) * E < M ^ 2 := by
  let u : ℕ := t + 64 * (2 * r) ^ 3
  let L : ℕ := (2 * r + 4).factorial
  let N : ℕ := L * (u + 1) + 2
  let M : ℤ := (2 : ℤ) ^ N - 1
  let E : ℤ :=
    (∑ x ∈ (2 ^ (L * (u + 1) + 1) * p * q).divisors, ((x : ℕ) : ℤ)) -
      2 * ((2 ^ (L * (u + 1) + 1) * p * q : ℕ) : ℤ)
  have h2r : 1 ≤ 2 * r := by omega
  have ht : 64 * (2 * r) ^ 3 ≤ u := by dsimp [u]; omega
  have hb := weird_abundance_reciprocal (2 * r) u p q h2r ht
    hp hq hpodd hqodd hpq hw
  change ((2 * r : ℕ) : ℤ) * E < M * (M + ((2 * r : ℕ) : ℤ)) at hb
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hb
  have hcube : 2 * r ≤ (2 * r) ^ 3 := le_self_pow h2r (by decide)
  have hcube64 : (2 * r) ^ 3 ≤ 64 * (2 * r) ^ 3 :=
    Nat.le_mul_of_pos_left _ (by decide)
  have hru : 2 * r ≤ u := hcube.trans (hcube64.trans ht)
  have hL : 1 ≤ L := Nat.factorial_pos _
  have huN : u + 2 ≤ N := by
    have hm : u + 1 ≤ L * (u + 1) := Nat.le_mul_of_pos_left _ hL
    dsimp [N]
    omega
  have hT : 2 * r + 2 < 2 ^ N :=
    lt_of_le_of_lt (by omega : 2 * r + 2 ≤ N) Nat.lt_two_pow_self
  have hTZ : (2 : ℤ) * (r : ℤ) + 2 < (2 : ℤ) ^ N := by exact_mod_cast hT
  have hM : 2 * (r : ℤ) < M := by dsimp [M]; omega
  have hMr : 0 < M * (M - 2 * (r : ℤ)) := mul_pos (by omega) (by omega)
  change (r : ℤ) * E < M ^ 2
  nlinarith only [hb, hMr]

end WeirdAbundance.GeneralProgressions
