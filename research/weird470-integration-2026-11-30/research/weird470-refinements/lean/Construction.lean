/-
A constructive residue family for primitive weird numbers.
Prepared for Maurizio Parton (@parton69), ChatGPT (GPT-6 Astra Pro), 2026-11-30.
The divisor subset decomposition is adapted from biondadave's accepted
conditional prime-gap proof, via OMA's Erdos470.parts.ii.R3.H1 proof.
Divisor-sum helpers are credited to ivillar; the binary-block setup to Iannucci.
The parametric residue certificate is developed in this session.
Apache-2.0.
-/
import GeneralAbundance

namespace WeirdAbundance.Construction

open Finset WeirdAbundance
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

lemma divisor_subset_decomp (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (t : Finset ℕ)
    (ht : t ⊆ (2 ^ k * p * q).divisors) :
    ∃ A0 B C : ℕ, ∑ d ∈ t, d = A0 + p * B + q * C ∧ A0 + 1 ≤ 2 ^ (k + 1) := by
  have e1 : ∑ d ∈ t.filter (fun d => p ∣ d), d = p * ∑ d ∈ t.filter (fun d => p ∣ d), d / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact (Nat.mul_div_cancel' hd.2).symm
  have e2 : ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d =
      q * ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact (Nat.mul_div_cancel' hd.2).symm
  have hsub : (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d) ⊆ (2 ^ k).divisors := by
    intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hnp⟩, hnq⟩ := hd
    have hdn := Nat.dvd_of_mem_divisors (ht hdt)
    have hcp : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
    have hcq : Nat.Coprime d q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq).symm
    have h1 : d ∣ 2 ^ k * p := Nat.Coprime.dvd_of_dvd_mul_right hcq hdn
    have h2 : d ∣ 2 ^ k := Nat.Coprime.dvd_of_dvd_mul_right hcp h1
    exact Nat.mem_divisors.mpr ⟨h2, by positivity⟩
  refine ⟨∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d,
    ∑ d ∈ t.filter (fun d => p ∣ d), d / p,
    ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q, ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not t (fun d => p ∣ d),
      ← Finset.sum_filter_add_sum_filter_not (t.filter (fun d => ¬ p ∣ d)) (fun d => q ∣ d),
      e1, e2]
    ring
  · calc ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d + 1
        ≤ ∑ d ∈ (2 ^ k).divisors, d + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) 1
      _ = 2 ^ (k + 1) := WeirdAbundance.sigma_two_pow k


/-- The three-block obstruction is sufficient, as well as necessary, for the
weirdness of the abundant two-prime family. -/
theorem weird_of_block_free (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p < q) (d E : ℤ)
    (hd : 2 ≤ d)
    (hpd : (p : ℤ) = ((2 : ℤ) ^ (k + 1) - 1) + d)
    (hE : E = ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) + 1) - d * (q : ℤ))
    (hE0 : 0 < E)
    (hfree : BlockFree ((2 : ℤ) ^ (k + 1) - 1) p q E) :
    (2 ^ k * p * q).Weird := by
  let m : ℕ := 2 ^ (k + 1) - 1
  let n : ℕ := 2 ^ k * p * q
  have hm : m + 1 = 2 ^ (k + 1) := by
    dsimp [m]
    have : 0 < (2 : ℕ) ^ (k + 1) := by positivity
    omega
  have hmZ : (m : ℤ) = (2 : ℤ) ^ (k + 1) - 1 := by
    have hh : (m : ℤ) + 1 = (2 : ℤ) ^ (k + 1) := by exact_mod_cast hm
    omega
  have hm3 : (3 : ℤ) ≤ m := by
    have hh : 4 ≤ 2 ^ (k + 1) := calc
      4 = (2 : ℕ) ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (show 3 ≤ m by omega)
  have hhalf : m + 1 = 2 * 2 ^ k := by rw [hm, pow_succ]; ring
  have hsig : (∑ x ∈ n.divisors, x) = m * (p + 1) * (q + 1) :=
    sigma_two_prime_product hp hq hp2 hq2 hpq.ne
  have hdouble : (m + 1) * p * q = 2 * n := by rw [hhalf]; dsimp [n]; ring
  rw [← hmZ] at hpd hE hfree
  have hsigZ : ((∑ x ∈ n.divisors, x : ℕ) : ℤ) =
      (m : ℤ) * ((p : ℤ) + 1) * ((q : ℤ) + 1) := by exact_mod_cast hsig
  have hdoubleZ : ((m : ℤ) + 1) * p * q = 2 * (n : ℤ) := by exact_mod_cast hdouble
  have hbalance : ((∑ x ∈ n.divisors, x : ℕ) : ℤ) = 2 * (n : ℤ) + E := by
    nlinarith only [hsigZ, hdoubleZ, hE, hpd]
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hpqZ : (p : ℤ) < q := by exact_mod_cast hpq
  have hEp : E < (m : ℤ) * p := by
    have hx := mul_nonneg (show 0 ≤ d - 1 by omega) hqpos.le
    nlinarith only [hE, hpd, hpqZ, hx, hd]
  have hEq : E < (m : ℤ) * q := by
    have hx := mul_lt_mul_of_pos_left hpqZ (show (0 : ℤ) < m by omega)
    omega
  change n.Weird
  refine ⟨?_, ?_⟩
  · apply Nat.abundant_iff_sum_divisors.mpr
    have hh : (2 : ℤ) * n < ((∑ x ∈ n.divisors, x : ℕ) : ℤ) := by omega
    exact_mod_cast hh
  · rintro ⟨_, s, hs, hsum⟩
    let T := n.properDivisors \ s
    have hTsum : (∑ x ∈ T, x) + n + n = ∑ x ∈ n.divisors, x := by
      have hsd := Finset.sum_sdiff hs (f := fun x : ℕ => x)
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      dsimp [T]
      omega
    have hTsumZ : ((∑ x ∈ T, x : ℕ) : ℤ) = E := by
      have hh : ((∑ x ∈ T, x : ℕ) : ℤ) + n + n =
          ((∑ x ∈ n.divisors, x : ℕ) : ℤ) := by exact_mod_cast hTsum
      omega
    have hsub : T ⊆ n.divisors := fun _ hx =>
      Nat.properDivisors_subset_divisors (Finset.sdiff_subset hx)
    obtain ⟨a, b, c, habc, ha⟩ := divisor_subset_decomp k p q hp hq T hsub
    have heabc : E = (a : ℤ) + (p : ℤ) * b + (q : ℤ) * c := by
      have hh : ((∑ x ∈ T, x : ℕ) : ℤ) =
          (a : ℤ) + (p : ℤ) * b + (q : ℤ) * c := by exact_mod_cast habc
      omega
    have haM : (a : ℤ) ≤ m := by exact_mod_cast (show a ≤ m by omega)
    have hbM : (b : ℤ) ≤ m := by
      by_contra hn
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hx := mul_lt_mul_of_pos_right (show (m : ℤ) < b by omega) hp0
      have hy : (0 : ℤ) ≤ (q : ℤ) * c := by positivity
      nlinarith only [heabc, hEp, hx, hy, (show (0 : ℤ) ≤ a by positivity)]
    have hcM : (c : ℤ) ≤ m := by
      by_contra hn
      have hx := mul_lt_mul_of_pos_right (show (m : ℤ) < c by omega) hqpos
      have hy : (0 : ℤ) ≤ (p : ℤ) * b := by positivity
      nlinarith only [heabc, hEq, hx, hy, (show (0 : ℤ) ≤ a by positivity)]
    exact hfree ⟨a, b, c, by positivity, haM, by positivity, hbM,
      by positivity, hcM, by nlinarith only [heabc]⟩

/-- A finite residue orbit gives a direct certificate of the block obstruction. -/
theorem residue_certificate (M d p q E h t s e A : ℤ)
    (hp : p = M + d) (hp0 : 0 < p) (hq0 : 0 < q)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (he : 0 < e)
    (hend : e + h * s < d)
    (hq : q = t * p + s) (hE : E + e = A * p)
    (hupper : E < (h + 1) * q) : BlockFree M p q E := by
  rintro ⟨a, b, c, ha0, haM, hb0, _, hc0, _, hrepr⟩
  have hch : c ≤ h := by
    by_contra hn
    have hx := mul_le_mul_of_nonneg_right (show h + 1 ≤ c by omega) hq0.le
    have hy := mul_nonneg hb0 hp0.le
    nlinarith only [hx, hy, hrepr, ha0, hupper]
  have hdiv : p ∣ a + e + c * s := by
    refine ⟨A - b - c * t, ?_⟩
    rw [hq] at hrepr
    nlinarith only [hrepr, hE]
  have hlo : 0 < a + e + c * s := by positivity
  have hhi : a + e + c * s < p := by
    have hx := mul_le_mul_of_nonneg_right hch hs
    nlinarith only [haM, hx, hp, hend]
  obtain ⟨z, hz⟩ := hdiv
  have hzpos : 0 < z := by
    by_contra hn
    have hx := mul_nonpos_of_nonneg_of_nonpos hp0.le (show z ≤ 0 by omega)
    nlinarith only [hz, hlo, hx]
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hp0.le
  nlinarith only [hx, hz, hhi]

/-- An explicit arithmetic family with a positive residue step and excess at
least q. Its parameters can be checked without a subset-sum search. -/
theorem positive_parameter_family (M d t r : ℤ)
    (hM : 3 ≤ M) (hr : 1 ≤ r) (hrt : r < t)
    (hMrel : M = t * (d + r) + r + 1)
    (hgap : (t + 1) * r + 1 < d) :
    let p := M + d
    let q := t * p + t + 1
    let E := M * (p + 1) - d * q
    2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ BlockFree M p q E := by
  let p := M + d
  let q := t * p + t + 1
  let E := M * (p + 1) - d * q
  let e := d - (t + 1) * r - 1
  let A := r * (t + 1) + 1
  change 2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ BlockFree M p q E
  have ht : 2 ≤ t := by omega
  have hd : 2 ≤ d := by
    have hx : 0 ≤ (t + 1) * r := by positivity
    omega
  have hdM : d < M := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) (show 0 ≤ d by omega)
    have hy : 0 ≤ t * r := by positivity
    nlinarith only [hMrel, hx, hy, hr]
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
    have hx := mul_nonpos_of_nonpos_of_nonneg (show r + 1 - t ≤ 0 by omega) hp0.le
    have hy : 0 ≤ (r + 1) * (t + 1) := by positivity
    dsimp [A] at hEeq
    dsimp [q]
    nlinarith only [hEeq, he, hx, hy]
  have hEr : E - r * q = (r + 1) * p - d + 1 := by
    dsimp [A, e] at hEeq
    dsimp [q]
    nlinarith only [hEeq]
  have hEq : q ≤ E := by
    have hx : 0 ≤ r * p := by positivity
    have hpD : d < p := by dsimp [p]; omega
    have hy := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hq0.le
    nlinarith only [hEr, hx, hpD, hy]
  refine ⟨hd, hdM, hpq, hEq, ?_⟩
  exact residue_certificate M d p q E r t (t + 1) e A rfl hp0 hq0
    (by omega) (by omega) he hend (by dsimp [q]; ring) hEeq hupper

/-- A parametric construction of actual weird numbers, conditional only on
primality of the two explicitly specified factors. -/
theorem weird_of_residue_parameters (k p q : ℕ) (d t r : ℤ)
    (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hr : 1 ≤ r) (hrt : r < t)
    (hMrel : (2 : ℤ) ^ (k + 1) - 1 = t * (d + r) + r + 1)
    (hgap : (t + 1) * r + 1 < d)
    (hpd : (p : ℤ) = (2 : ℤ) ^ (k + 1) - 1 + d)
    (hqd : (q : ℤ) = t * p + t + 1) :
    (2 ^ k * p * q).Weird := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  have hM : 3 ≤ M := by
    have hh : (4 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := calc
      4 = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [M]
    omega
  have hparam := positive_parameter_family M d t r hM hr hrt hMrel hgap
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
  apply weird_of_block_free k p q hk hp hq hp2 hq2 hpq d
    (M * ((p : ℤ) + 1) - d * (q : ℤ)) hd hpd rfl
  · omega
  · exact hfree

theorem sigma_prime {p : ℕ} (hp : p.Prime) : (∑ i ∈ p.divisors, i) = p + 1 := by
  rw [hp.sum_divisors]

theorem coprime_two_pow {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (i : ℕ) : (2 ^ i).Coprime p :=
  Nat.Coprime.pow_left i ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))

theorem deficient_bound_aux (s M K p q : ℕ) (hs : s + 1 = M) (hM : M ≤ K) (hp : 2 * K < p) (hq : 2 * K < q) :
    s * (p + 1) * (q + 1) ≤ M * p * q := by
  subst hs
  have h1 : 2 * K + 1 ≤ p := hp
  have h2 : 2 * K + 1 ≤ q := hq
  zify at *
  have e1 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have e2 := mul_le_mul_of_nonneg_right hM (show (0 : ℤ) ≤ p + q + 1 by positivity)
  nlinarith

theorem not_weird_of_sigma_le {d : ℕ} (h : 2 * d ≥ ∑ x ∈ d.divisors, x) : ¬ d.Weird := by
  rintro ⟨ha, -⟩
  rw [Nat.abundant_iff_sum_divisors] at ha
  omega


/-- Proper divisors are deficient for this two-prime family. This classical
argument is adapted from the accepted OMA proof credited in the file header. -/
theorem proper_divisors_not_weird (k p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hNp : 2 ^ (k + 1) < p) :
    ∀ d ∈ (2 ^ k * p * q).properDivisors, ¬ d.Weird := by
  let N := 2 ^ (k + 1)
  have hN : N = 2 ^ (k + 1) := rfl
  have hNq : N < q := by dsimp [N]; omega
  have hNp' : N < p := hNp
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hK : N = 2 * 2 ^ k := by rw [hN, pow_succ]; ring
  have h2p : 2 < p := by omega
  have h2q : 2 < q := by omega
  intro d hd
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨hdn, hdlt⟩ := hd
  obtain ⟨y, z, hy, hz, rfl⟩ := dvd_mul.1 hdn
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.1 hy
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hu
  have si := WeirdAbundance.sigma_two_pow i
  have hMi : 2 ^ (i + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  rcases (Nat.dvd_prime hp).1 hv with h1 | h1 <;> rcases (Nat.dvd_prime hq).1 hz with h2 | h2 <;>
    rw [h1, h2] at hdlt ⊢
  · apply not_weird_of_sigma_le
    simp only [mul_one]
    omega
  · apply not_weird_of_sigma_le
    rw [mul_one, WeirdAbundance.sigma_coprime_mul (coprime_two_pow hq h2q i), sigma_prime hq]
    set s := ∑ x ∈ (2 ^ i).divisors, x
    nlinarith
  · apply not_weird_of_sigma_le
    rw [mul_one, WeirdAbundance.sigma_coprime_mul (coprime_two_pow hp h2p i), sigma_prime hp]
    set s := ∑ x ∈ (2 ^ i).divisors, x
    nlinarith
  · apply not_weird_of_sigma_le
    have cpi : (2 ^ i * p).Coprime q :=
      Nat.Coprime.mul_left (coprime_two_pow hq h2q i) ((Nat.coprime_primes hp hq).2 hpq.ne)
    rw [WeirdAbundance.sigma_coprime_mul cpi, WeirdAbundance.sigma_coprime_mul (coprime_two_pow hp h2p i), sigma_prime hp, sigma_prime hq]
    have hik : i < k := by
      rcases Nat.lt_or_ge i k with h | h
      · exact h
      · exfalso; have : i = k := by omega
        subst this; omega
    have hMk : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := deficient_bound_aux (∑ x ∈ (2 ^ i).divisors, x) (2 ^ (i + 1)) (2 ^ k) p q si hMk (by omega) (by omega)
    rw [hM2] at this
    linarith

/-- The residue construction produces a primitive weird number whenever its
explicit two factors are prime. No prime-distribution assumption is hidden. -/
theorem primitive_weird_of_residue_parameters (k p q : ℕ) (d t r : ℤ)
    (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hr : 1 ≤ r) (hrt : r < t)
    (hMrel : (2 : ℤ) ^ (k + 1) - 1 = t * (d + r) + r + 1)
    (hgap : (t + 1) * r + 1 < d)
    (hpd : (p : ℤ) = (2 : ℤ) ^ (k + 1) - 1 + d)
    (hqd : (q : ℤ) = t * p + t + 1) :
    (2 ^ k * p * q).Weird ∧
      ∀ a ∈ (2 ^ k * p * q).properDivisors, ¬ a.Weird := by
  refine ⟨weird_of_residue_parameters k p q d t r hk hp hq hr hrt hMrel hgap hpd hqd, ?_⟩
  have ht : 2 ≤ t := by omega
  have hd : 2 ≤ d := by
    have hx : 0 ≤ (t + 1) * r := by positivity
    omega
  have hpN : (2 : ℤ) ^ (k + 1) < (p : ℤ) := by omega
  have hpN' : 2 ^ (k + 1) < p := by exact_mod_cast hpN
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hpqZ : (p : ℤ) < q := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) hp0
    nlinarith only [hqd, hx, ht]
  have hpq : p < q := by exact_mod_cast hpqZ
  exact proper_divisors_not_weird k p q hp hq hpq hpN'

/-- A small, completely certified example of the parametric construction.
This number is already known; it illustrates the E≥q regime. -/
theorem parametric_example : (2 ^ 7 * 281 * 2539).Weird ∧
    ∀ a ∈ (2 ^ 7 * 281 * 2539).properDivisors, ¬ a.Weird := by
  apply primitive_weird_of_residue_parameters 7 281 2539 26 9 2 <;> norm_num

end WeirdAbundance.Construction

namespace WeirdAbundance.Construction

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Primitive form of the sufficient block-free criterion. -/
theorem primitive_weird_of_block_free (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p < q) (d E : ℤ)
    (hd : 2 ≤ d)
    (hpd : (p : ℤ) = ((2 : ℤ) ^ (k + 1) - 1) + d)
    (hE : E = ((2 : ℤ) ^ (k + 1) - 1) * ((p : ℤ) + 1) - d * (q : ℤ))
    (hE0 : 0 < E)
    (hfree : BlockFree ((2 : ℤ) ^ (k + 1) - 1) p q E) :
    (2 ^ k * p * q).Weird ∧
      ∀ a ∈ (2 ^ k * p * q).properDivisors, ¬ a.Weird := by
  refine ⟨weird_of_block_free k p q hk hp hq hp2 hq2 hpq d E hd hpd hE hE0 hfree, ?_⟩
  have hpN : (2 : ℤ) ^ (k + 1) < (p : ℤ) := by omega
  have hpN' : 2 ^ (k + 1) < p := by exact_mod_cast hpN
  exact proper_divisors_not_weird k p q hp hq hpq hpN'

/-- A known primitive weird example whose excess is at least its larger prime.
Its residue certificate has h=5 and signed step s=9. -/
theorem subquadratic_regime_example : (2 ^ 8 * 569 * 4561).Weird ∧
    ∀ a ∈ (2 ^ 8 * 569 * 4561).properDivisors, ¬ a.Weird := by
  apply primitive_weird_of_block_free 8 569 4561 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 58 26732
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num
  apply residue_certificate 511 58 569 4561 26732 5 8 9 11 47 <;> norm_num

/-- A known example illustrating abundance close to M²/3 at a Fermat prime.
This does not assert a new record or a new number. -/
theorem near_one_third_example : (2 ^ 15 * 65537 * 1433916791).Weird ∧
    ∀ a ∈ (2 ^ 15 * 65537 * 1433916791).properDivisors, ¬ a.Weird := by
  apply primitive_weird_of_block_free 15 65537 1433916791 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 1427199248
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num
  apply residue_certificate 65535 2 65537 1433916791 1427199248 0 21879 32768 1 21777 <;>
    norm_num

/-- A known non-Fermat example with abundance close to M²/5. -/
theorem near_one_fifth_example : (2 ^ 15 * 65539 * 862050851).Weird ∧
    ∀ a ∈ (2 ^ 15 * 65539 * 862050851).properDivisors, ¬ a.Weird := by
  apply primitive_weird_of_block_free 15 65539 862050851 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 846960496
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num
  apply residue_certificate 65535 4 65539 862050851 846960496 0 13153 16384 1 12923 <;>
    norm_num

end WeirdAbundance.Construction

namespace WeirdAbundance.Construction

/-- The arithmetic sharpness family really satisfies all size assumptions of
the E≥q branch, in addition to its block-freeness and growth estimates. -/
theorem sharp_family_admissible (t : ℤ) (ht : 2 ≤ t) :
    let M := t ^ 3 + t ^ 2 + t
    let d := t ^ 2 + 1
    let p := M + d
    let q := t * p + t + 1
    let E := t ^ 2 * p - 1
    3 ≤ M ∧ 2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ 0 < E := by
  let M := t ^ 3 + t ^ 2 + t
  let d := t ^ 2 + 1
  let p := M + d
  let q := t * p + t + 1
  let E := t ^ 2 * p - 1
  change 3 ≤ M ∧ 2 ≤ d ∧ d < M ∧ p < q ∧ q ≤ E ∧ 0 < E
  have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht, sq_nonneg (t - 1)]
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have hM : 3 ≤ M := by dsimp [M]; omega
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdM : d < M := by dsimp [d, M]; omega
  have hp0 : 0 < p := by dsimp [p]; omega
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hpq : p < q := by
    have hx := mul_nonneg (show 0 ≤ t - 1 by omega) hp0.le
    dsimp [q]
    nlinarith only [hx, ht]
  have hcoeff : 2 ≤ t ^ 2 - t := by
    have hx := mul_nonneg (show 0 ≤ t - 2 by omega) (show 0 ≤ t + 1 by omega)
    nlinarith only [hx]
  have hpbound : t + 1 ≤ p := by dsimp [p, M, d]; omega
  have hEq : q ≤ E := by
    have hx := mul_le_mul_of_nonneg_right hcoeff hp0.le
    dsimp [q, E]
    nlinarith only [hx, hpbound, ht]
  exact ⟨hM, hd, hdM, hpq, hEq, lt_of_lt_of_le hq0 hEq⟩

end WeirdAbundance.Construction
