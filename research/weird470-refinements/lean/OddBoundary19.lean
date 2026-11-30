/-
An exact primitive-abundant, pseudoperfect example at 3-adic valuation nineteen.
Prepared for Maurizio Parton (@parton69), with ChatGPT (GPT-6 Astra Pro), 2026-11-30.
Released under Apache-2.0.
-/
import OddHighExponent.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
The exact integer and its excess-subset witness were found by the mathematical
exploration branch. The private helper proofs are reused from the previously
verified OddBoundary17.lean; its deficient-index helpers follow the accepted
Left to Solve odd_weird_prime_div.R1.H1 proof. No numerical oracle is trusted:
all factorization, divisor-sum and subset statements are checked by the kernel.
This example is pseudoperfect and therefore not weird. No record claim is made.
-/

namespace OddHighExponent.Boundary19

open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem deficient_iff_index_lt_two (n : ℕ) (hn : n ≠ 0) :
    n.Deficient ↔ n.abundancyIndex < 2 := by
  rw [Nat.abundancyIndex, div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  norm_cast
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

private theorem deficient_of_dvd {m n : ℕ} (hn : n.Deficient) (hm : m ∣ n) :
    m.Deficient := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.pos
  have hm0 : m ≠ 0 := by intro hm0; subst m; simp at hm; exact hn0 hm
  rw [deficient_iff_index_lt_two m hm0]
  exact lt_of_le_of_lt (Nat.abundancyIndex_le_of_dvd hn0 hm)
    ((deficient_iff_index_lt_two n hn0).mp hn)

private theorem deficient_of_sigma_lt {n : ℕ}
    (h : (∑ d ∈ n.divisors, d) < 2*n) : n.Deficient := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  unfold Nat.Deficient
  omega

private theorem all_proper_deficient {n : ℕ} (_hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (n / p).Deficient) :
    ∀ d ∈ n.properDivisors, d.Deficient := by
  intro d hd
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨k, hk⟩ := hdvd
  have hkne : k ≠ 1 := by intro h1; rw [h1, mul_one] at hk; omega
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hkne
  have hpn : p ∣ n := by rw [hk]; exact dvd_mul_of_dvd_right hpk d
  have hdp : d*p ∣ n := by rw [hk]; exact Nat.mul_dvd_mul_left d hpk
  exact deficient_of_dvd (h p hp hpn)
    ((Nat.dvd_div_iff_mul_dvd hpn).mpr (by simpa only [Nat.mul_comm] using hdp))

private theorem coordinate_factorization (xs : Coordinates)
    (hp : ∀ x ∈ xs, x.1.Prime) (p : ℕ) :
    (number xs).factorization p = (xs.map fun x => if x.1 = p then x.2 else 0).sum := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have ht : ∀ y ∈ xs, y.1.Prime := fun y hy => hp y (by simp [hy])
    rw [number_cons, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (number_pos ht).ne',
      Finsupp.add_apply, hx.factorization_pow]
    simp only [Finsupp.single_apply, List.map_cons, List.sum_cons]
    rw [ih ht]

private theorem coordinate_primeFactors (xs : Coordinates)
    (hp : ∀ x ∈ xs, x.1.Prime) (he : ∀ x ∈ xs, 0 < x.2) :
    (number xs).primeFactors = (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxe := he x (by simp)
    have ht : ∀ y ∈ xs, y.1.Prime := fun y hy => hp y (by simp [hy])
    have hte : ∀ y ∈ xs, 0 < y.2 := fun y hy => he y (by simp [hy])
    rw [number_cons, Nat.primeFactors_mul (pow_ne_zero _ hx.ne_zero) (number_pos ht).ne',
      Nat.primeFactors_prime_pow hxe.ne' hx, ih ht hte]
    simp

private theorem pseudoperfect_of_excess_subset {n E : ℕ} (hn : 0 < n)
    (hbalance : (∑ d ∈ n.divisors, d) = 2*n + E)
    {s : Finset ℕ} (hs : s ⊆ n.properDivisors) (hsum : (∑ d ∈ s, d) = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hproper := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hdiff := Finset.sum_sdiff hs (f := fun d => d)
  omega

private theorem coordinates_three (a b c d e f : ℕ) :
    PrimeCoordinates [(3, a), (5, b), (11, c), (61, d), (643, e), (1871, f)] := by
  norm_num [PrimeCoordinates, List.pairwise_cons]

private theorem sigma_three_0 :
    (∑ d ∈ (8777178125762635070955 : ℕ).divisors, d) = 17554356252513568857600 := by
  have h := divisorSum_eq (coordinates_three 19 1 1 1 1 2)
  change 17554356252513568857600 = ∑ d ∈ (8777178125762635070955 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_three_1 :
    (∑ d ∈ (2925726041920878356985 : ℕ).divisors, d) = 5851452080814829481664 := by
  have h := divisorSum_eq (coordinates_three 18 1 1 1 1 2)
  change 5851452080814829481664 = ∑ d ∈ (2925726041920878356985 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_three_2 :
    (∑ d ∈ (1755435625152527014191 : ℕ).divisors, d) = 2925726042085594809600 := by
  have h := divisorSum_eq (coordinates_three 19 0 1 1 1 2)
  change 2925726042085594809600 = ∑ d ∈ (1755435625152527014191 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_three_3 :
    (∑ d ∈ (797925284160239551905 : ℕ).divisors, d) = 1462863021042797404800 := by
  have h := divisorSum_eq (coordinates_three 19 1 0 1 1 2)
  change 1462863021042797404800 = ∑ d ∈ (797925284160239551905 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_three_4 :
    (∑ d ∈ (143888165996108771655 : ℕ).divisors, d) = 283134778266347884800 := by
  have h := divisorSum_eq (coordinates_three 19 1 1 0 1 2)
  change 283134778266347884800 = ∑ d ∈ (143888165996108771655 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_three_5 :
    (∑ d ∈ (13650354783456664185 : ℕ).divisors, d) = 27258317162288150400 := by
  have h := divisorSum_eq (coordinates_three 19 1 1 1 0 2)
  change 27258317162288150400 = ∑ d ∈ (13650354783456664185 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_three_6 :
    (∑ d ∈ (4691169495330109605 : ℕ).divisors, d) = 9382336312443494400 := by
  have h := divisorSum_eq (coordinates_three 19 1 1 1 1 1)
  change 9382336312443494400 = ∑ d ∈ (4691169495330109605 : ℕ).divisors, d at h
  exact h.symm

private theorem prime_factors_three :
    (8777178125762635070955 : ℕ).primeFactors = {3, 5, 11, 61, 643, 1871} := by
  have h := coordinate_primeFactors [(3, 19), (5, 1), (11, 1), (61, 1), (643, 1), (1871, 2)]
    (coordinates_three 19 1 1 1 1 2).1 (by norm_num)
  change (8777178125762635070955 : ℕ).primeFactors = ([3, 5, 11, 61, 643, 1871] : List ℕ).toFinset at h
  simpa using h

private theorem valuation_three_3 : (8777178125762635070955 : ℕ).factorization 3 = 19 := by
  have h := coordinate_factorization [(3, 19), (5, 1), (11, 1), (61, 1), (643, 1), (1871, 2)]
    (coordinates_three 19 1 1 1 1 2).1 3
  change (8777178125762635070955 : ℕ).factorization 3 = 19 at h
  exact h

private theorem valuation_three_1871 : (8777178125762635070955 : ℕ).factorization 1871 = 2 := by
  have h := coordinate_factorization [(3, 19), (5, 1), (11, 1), (61, 1), (643, 1), (1871, 2)]
    (coordinates_three 19 1 1 1 1 2).1 1871
  change (8777178125762635070955 : ℕ).factorization 1871 = 2 at h
  exact h

theorem abundant_three : (8777178125762635070955 : ℕ).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sigma_three_0]
  norm_num

theorem primitive_three : ∀ d ∈ (8777178125762635070955 : ℕ).properDivisors, d.Deficient := by
  apply all_proper_deficient (by norm_num)
  intro p hp hd
  have hm : p ∈ (8777178125762635070955 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [prime_factors_three] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (2925726041920878356985 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_three_1]
    norm_num
  · change (1755435625152527014191 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_three_2]
    norm_num
  · change (797925284160239551905 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_three_3]
    norm_num
  · change (143888165996108771655 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_three_4]
    norm_num
  · change (13650354783456664185 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_three_5]
    norm_num
  · change (4691169495330109605 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_three_6]
    norm_num

theorem pseudoperfect_three : (8777178125762635070955 : ℕ).Pseudoperfect := by
  apply pseudoperfect_of_excess_subset (E := 988298715690)
    (s := {980807004045, 7265237067, 225053235, 1406241, 14823, 243, 33, 3}) (by norm_num)
  · rw [sigma_three_0]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.mem_properDivisors]
  · norm_num

/-- The third boundary integer is pseudoperfect and hence is not weird. -/
theorem not_weird_three : ¬ (8777178125762635070955 : ℕ).Weird :=
  fun hw => hw.2 pseudoperfect_three

/-- Its location separates the original 10^21 cutoff from the scaled 9·10^21 cutoff. -/
theorem range_three : (10^21 : ℕ) < 8777178125762635070955 ∧ (8777178125762635070955 : ℕ) < 9*10^21 := by
  norm_num

/-- Exact structural data for the third primitive-abundant, pseudoperfect example. -/
theorem boundary_example_three :
    let n : ℕ := 8777178125762635070955
    n < 10^22 ∧ Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.factorization 3 = 19 ∧
    n.primeFactors.card = 6 ∧ n.factorization 1871 = 2 ∧
    (∀ p ∈ n.primeFactors, p ≤ 1871) ∧ n.Pseudoperfect := by
  dsimp only
  refine ⟨by norm_num, ⟨4388589062881317535477, by norm_num⟩, abundant_three, primitive_three,
    valuation_three_3, ?_, valuation_three_1871, ?_, pseudoperfect_three⟩
  · rw [prime_factors_three]; decide +kernel
  · intro p hp; rw [prime_factors_three] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega

end OddHighExponent.Boundary19
