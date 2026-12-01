/-
A small-offset criterion for the one-block regime of weird 2^k p q.
Prepared for Maurizio Parton, 30 November 2026. Apache-2.0.
The residue orbit is imported from GeneralAbundance.lean; the divisor bridge
is adapted from the preceding IannucciBound.lean.
-/
import GeneralAbundance

namespace WeirdAbundance.SmallOffset
set_option maxHeartbeats 4000000

/-- If the smaller-prime offset satisfies d(d-2) ≤ M, a block-free
excess cannot reach the larger prime. -/
theorem block_free_small_offset {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M+d) (hq : p < q)
    (hE : E = M*(p+1)-d*q) (hepos : 0 < E)
    (hfree : BlockFree M p q E) (hsmall : d*(d-2) ≤ M) :
    E < q ∧ (d+1)*E < M*(M+d+1) := by
  have hEq : E < q := by
    by_contra hn
    obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hepos hfree (by omega)
    have hh := o.h_pos
    have hstep : |o.s| ≤ d-2 := by
      have hm := mul_nonneg (show 0 ≤ o.h-1 by omega) (abs_nonneg o.s)
      nlinarith only [hm,o.span]
    have hpmin : d*(d-1) ≤ p := by nlinarith only [hp,hsmall]
    rcases le_total 0 o.s with hs | hs
    · have slo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
      have shi : o.s ≤ d-2 := by simpa only [abs_of_nonneg hs] using hstep
      have xlo : 0 < d*(o.s+1)-o.e := by
        nlinarith only [o.e_lt,hd,mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ o.s-2 by omega)]
      have pdvd := Int.le_of_dvd xlo o.e_congr
      have hm := mul_le_mul_of_nonneg_left (show o.s+1 ≤ d-1 by omega) (show 0 ≤ d by omega)
      nlinarith only [pdvd,hm,hpmin,o.e_pos]
    · have slo : 2 ≤ -o.s := by simpa only [abs_of_nonpos hs] using o.abs_lower
      have shi : -o.s ≤ d-2 := by simpa only [abs_of_nonpos hs] using hstep
      have xlo : 0 < o.e+d*(-o.s-1) := by
        nlinarith only [o.e_pos,hd,mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ -o.s-1 by omega)]
      have xdvd : p ∣ o.e+d*(-o.s-1) := by
        have heq : o.e+d*(-o.s-1) = -(d*(o.s+1)-o.e) := by ring
        rw [heq]
        exact dvd_neg.mpr o.e_congr
      have pdvd := Int.le_of_dvd xlo xdvd
      have hm := mul_le_mul_of_nonneg_left (show -o.s-1 ≤ d-3 by omega) (show 0 ≤ d by omega)
      nlinarith only [pdvd,hm,hpmin,o.e_lt,hd]
  refine ⟨hEq,?_⟩
  have hmul := mul_pos (show 0 < d by omega) (show 0 < q-E by omega)
  rw [hp] at hE
  nlinarith only [hmul,hE]

open Finset

/-- A reusable bridge from the genuine Nat.Weird predicate to the integer
parameters and the forbidden three-block representation. -/
theorem weird_arithmetic_data (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    let M : ℤ := (2 : ℤ)^(k+1)-1
    let E : ℤ := (∑ x ∈ (2^k*p*q).divisors, (x : ℤ))-2*((2^k*p*q : ℕ) : ℤ)
    3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ)-M ∧ Even ((p : ℤ)-M) ∧ (p : ℤ)-M < M ∧
      E = M*((p : ℤ)+1)-((p : ℤ)-M)*(q : ℤ) ∧ 0 < E ∧ BlockFree M p q E := by
  let m : ℕ := 2 ^ (k + 1) - 1
  let n : ℕ := 2 ^ k * p * q
  let e : ℕ := (∑ x ∈ n.divisors, x) - 2 * n
  let d : ℤ := (p : ℤ) - (m : ℤ)
  have hp2 : p ≠ 2 := by intro hh; obtain ⟨r, hr⟩ := hpodd; omega
  have hq2 : q ≠ 2 := by intro hh; obtain ⟨r, hr⟩ := hqodd; omega
  have hm : m + 1 = 2 ^ (k + 1) := by
    dsimp [m]
    have : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  have hhalf : m + 1 = 2 * 2 ^ k := by rw [hm, pow_succ]; ring
  have hfour : 4 ≤ 2 ^ (k + 1) := by
    calc
      4 = (2 : ℕ) ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm3 : 3 ≤ m := by omega
  have hM : (3 : ℤ) ≤ m := by exact_mod_cast hm3
  have hhalfZ : (m : ℤ) + 1 = 2 * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hhalf
  have hModd : Odd (m : ℤ) :=
    ⟨((2 ^ k : ℕ) : ℤ) - 1, by linarith only [hhalfZ]⟩
  have hps := weird_small_prime_lower hp hq hp2 hw
  obtain ⟨u, hu⟩ := hpodd
  have hpM : m + 2 ≤ p := by omega
  have hd : (2 : ℤ) ≤ d := by
    have hh : (m : ℤ) + 2 ≤ p := by exact_mod_cast hpM
    dsimp [d]
    omega
  have hpZ : (p : ℤ) = (m : ℤ) + d := by dsimp [d]; ring
  have hqZ : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hdeven : Even d := by
    obtain ⟨v, hv⟩ := hModd
    have huZ : (p : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
    exact ⟨(u : ℤ) - v, by dsimp [d]; linarith only [huZ, hv]⟩
  have hab : 2 * n < ∑ x ∈ n.divisors, x :=
    Nat.abundant_iff_sum_divisors.mp hw.1
  have hbalance : (∑ x ∈ n.divisors, x) = 2 * n + e := by dsimp [e]; omega
  have he0 : 0 < e := by dsimp [e]; omega
  have hepos : (0 : ℤ) < e := by exact_mod_cast he0
  have hsig : (∑ x ∈ n.divisors, x) = m * (p + 1) * (q + 1) :=
    sigma_two_prime_product hp hq hp2 hq2 hpq.ne
  have hdouble : (m + 1) * p * q = 2 * n := by
    rw [hhalf]
    dsimp [n]
    ring
  have hE : (e : ℤ) = (m : ℤ) * ((p : ℤ) + 1) - d * (q : ℤ) := by
    have htot : (m : ℤ) * ((p : ℤ) + 1) * ((q : ℤ) + 1) = 2 * (n : ℤ) + e := by
      exact_mod_cast (hsig.symm.trans hbalance)
    have htwo : ((m : ℤ) + 1) * p * q = 2 * (n : ℤ) := by exact_mod_cast hdouble
    dsimp [d]
    nlinarith only [htot, htwo]
  have hdM : d < (m : ℤ) := by
    by_contra hbad
    have h1 := mul_le_mul_of_nonneg_left (show (p : ℤ) + 1 ≤ q by omega)
      (show 0 ≤ d by omega)
    have h2 := mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ d by omega)
      (show 0 ≤ (p : ℤ) + 1 by positivity)
    nlinarith only [hE, hepos, h1, h2]
  have hfree : BlockFree (m : ℤ) p q e := by
    rintro ⟨a, b, c, ha0, ham, hb0, hbm, hc0, hcm, heq⟩
    have haeq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
    have hbeq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    have hceq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
    have ha' : a.toNat ≤ m := by exact_mod_cast (show (a.toNat : ℤ) ≤ m by omega)
    have hb' : b.toNat ≤ m := by exact_mod_cast (show (b.toNat : ℤ) ≤ m by omega)
    have hc' : c.toNat ≤ m := by exact_mod_cast (show (c.toNat : ℤ) ≤ m by omega)
    apply weird_three_blocks_free hp hq hp2 hq2 hpq.ne hw hbalance
    refine ⟨a.toNat, b.toNat, c.toNat, by omega, by omega, by omega, ?_⟩
    have heq' : (e : ℤ) = (a.toNat : ℤ) + (b.toNat : ℤ) * p + (c.toNat : ℤ) * q := by
      simpa only [haeq, hbeq, hceq] using heq
    exact_mod_cast heq'
  have hmZ : (m : ℤ)+1 = (2 : ℤ)^(k+1) := by exact_mod_cast hm
  have hmAs : (2 : ℤ)^(k+1)-1 = (m : ℤ) := by omega
  have heZ : (∑ x ∈ n.divisors, (x : ℤ))-2*(n : ℤ) = (e : ℤ) := by
    have hh : (∑ x ∈ n.divisors, (x : ℤ)) = 2*(n : ℤ)+e := by
      have hc : ((∑ x ∈ n.divisors, x : ℕ) : ℤ) = 2*(n : ℤ)+e := by exact_mod_cast hbalance
      simpa only [Nat.cast_sum] using hc
    omega
  dsimp only
  change 3 ≤ (2 : ℤ)^(k+1)-1 ∧ Odd ((2 : ℤ)^(k+1)-1) ∧
    2 ≤ (p : ℤ)-((2 : ℤ)^(k+1)-1) ∧ Even ((p : ℤ)-((2 : ℤ)^(k+1)-1)) ∧
    (p : ℤ)-((2 : ℤ)^(k+1)-1) < (2 : ℤ)^(k+1)-1 ∧
    (∑ x ∈ n.divisors, (x : ℤ))-2*(n : ℤ) =
      ((2 : ℤ)^(k+1)-1)*((p : ℤ)+1)-((p : ℤ)-((2 : ℤ)^(k+1)-1))*(q : ℤ) ∧
    0 < (∑ x ∈ n.divisors, (x : ℤ))-2*(n : ℤ) ∧
    BlockFree ((2 : ℤ)^(k+1)-1) p q ((∑ x ∈ n.divisors, (x : ℤ))-2*(n : ℤ))
  rw [hmAs,heZ]
  exact ⟨hM,hModd,hd,hdeven,hdM,hE,hepos,hfree⟩

/-- For actual weird numbers, an offset satisfying d(d-2) ≤ M gives both
E < q and the sharp elementary d-dependent abundance estimate. -/
theorem weird_small_offset (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2^k*p*q).Weird)
    (hsmall : ((p : ℤ)-((2 : ℤ)^(k+1)-1))*((p : ℤ)-((2 : ℤ)^(k+1)-1)-2) ≤
      (2 : ℤ)^(k+1)-1) :
    let M : ℤ := (2 : ℤ)^(k+1)-1
    let E : ℤ := (∑ x ∈ (2^k*p*q).divisors, (x : ℤ))-2*((2^k*p*q : ℕ) : ℤ)
    E < q ∧ ((p : ℤ)-M+1)*E < M*((p : ℤ)+1) := by
  obtain ⟨hM,_,hd,_,hdM,hE,hepos,hfree⟩ := weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  have hqZ : (p : ℤ) < q := by exact_mod_cast hpq
  have h := block_free_small_offset hM hd hdM (by ring) hqZ hE hepos hfree hsmall
  simpa only [add_sub_cancel] using h

end WeirdAbundance.SmallOffset
