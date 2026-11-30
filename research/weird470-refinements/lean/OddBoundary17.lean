/-
Exact semiperfect boundary witnesses for the high-three-exponent exclusion.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
Source prepared by the mathematical exploration branch and independently
completed and audited by the prior-results branch.
-/
import OddHighExponent.Core

/-!
Exact exponent-17 boundary examples for the exponent-18 structural exclusion.
The generic deficient-index helpers follow the accepted Left to Solve file
Erdos470.erdos_470.variants.odd_weird_prime_div.R1.H1.lean. All numerical
witnesses below are checked by Lean's kernel. The examples are pseudoperfect,
not odd weird numbers, and no discovery/record claim is made for the integers.
-/

namespace OddHighExponent.Boundary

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

private theorem coordinates_one (a b c d e f : ℕ) :
    PrimeCoordinates [(3, a), (5, b), (11, c), (67, d), (331, e), (1933, f)] := by
  norm_num [PrimeCoordinates, List.pairwise_cons]

private theorem sigma_one_0 :
    (∑ d ∈ (588559703517797997645 : ℕ).divisors, d) = 1177119409828439960064 := by
  have h := divisorSum_eq (coordinates_one 17 1 1 1 1 2)
  change 1177119409828439960064 = ∑ d ∈ (588559703517797997645 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_one_1 :
    (∑ d ∈ (196186567839265999215 : ℕ).divisors, d) = 392373134583912683136 := by
  have h := divisorSum_eq (coordinates_one 16 1 1 1 1 2)
  change 392373134583912683136 = ∑ d ∈ (196186567839265999215 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_one_2 :
    (∑ d ∈ (117711940703559599529 : ℕ).divisors, d) = 196186568304739993344 := by
  have h := divisorSum_eq (coordinates_one 17 0 1 1 1 2)
  change 196186568304739993344 = ∑ d ∈ (117711940703559599529 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_one_3 :
    (∑ d ∈ (53505427592527090695 : ℕ).divisors, d) = 98093284152369996672 := by
  have h := divisorSum_eq (coordinates_one 17 1 0 1 1 2)
  change 98093284152369996672 = ∑ d ∈ (53505427592527090695 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_one_4 :
    (∑ d ∈ (8784473186832805935 : ℕ).divisors, d) = 17310579556300587648 := by
  have h := divisorSum_eq (coordinates_one 17 1 1 0 1 2)
  change 17310579556300587648 = ∑ d ∈ (8784473186832805935 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_one_5 :
    (∑ d ∈ (1778125992500900295 : ℕ).divisors, d) = 3545540391049517952 := by
  have h := divisorSum_eq (coordinates_one 17 1 1 1 0 2)
  change 3545540391049517952 = ∑ d ∈ (1778125992500900295 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_one_6 :
    (∑ d ∈ (304479929393584065 : ℕ).divisors, d) = 608959697339814912 := by
  have h := divisorSum_eq (coordinates_one 17 1 1 1 1 1)
  change 608959697339814912 = ∑ d ∈ (304479929393584065 : ℕ).divisors, d at h
  exact h.symm

private theorem prime_factors_one :
    (588559703517797997645 : ℕ).primeFactors = {3, 5, 11, 67, 331, 1933} := by
  have h := coordinate_primeFactors [(3, 17), (5, 1), (11, 1), (67, 1), (331, 1), (1933, 2)]
    (coordinates_one 17 1 1 1 1 2).1 (by norm_num)
  change (588559703517797997645 : ℕ).primeFactors = ([3, 5, 11, 67, 331, 1933] : List ℕ).toFinset at h
  simpa using h

private theorem valuation_one_3 : (588559703517797997645 : ℕ).factorization 3 = 17 := by
  have h := coordinate_factorization [(3, 17), (5, 1), (11, 1), (67, 1), (331, 1), (1933, 2)]
    (coordinates_one 17 1 1 1 1 2).1 3
  change (588559703517797997645 : ℕ).factorization 3 = 17 at h
  exact h

private theorem valuation_one_1933 : (588559703517797997645 : ℕ).factorization 1933 = 2 := by
  have h := coordinate_factorization [(3, 17), (5, 1), (11, 1), (67, 1), (331, 1), (1933, 2)]
    (coordinates_one 17 1 1 1 1 2).1 1933
  change (588559703517797997645 : ℕ).factorization 1933 = 2 at h
  exact h

theorem abundant_one : (588559703517797997645 : ℕ).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sigma_one_0]
  norm_num

theorem primitive_one : ∀ d ∈ (588559703517797997645 : ℕ).properDivisors, d.Deficient := by
  apply all_proper_deficient (by norm_num)
  intro p hp hd
  have hm : p ∈ (588559703517797997645 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [prime_factors_one] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (196186567839265999215 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_one_1]
    norm_num
  · change (117711940703559599529 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_one_2]
    norm_num
  · change (53505427592527090695 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_one_3]
    norm_num
  · change (8784473186832805935 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_one_4]
    norm_num
  · change (1778125992500900295 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_one_5]
    norm_num
  · change (304479929393584065 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_one_6]
    norm_num

theorem pseudoperfect_one : (588559703517797997645 : ℕ).Pseudoperfect := by
  apply pseudoperfect_of_excess_subset (E := 2792843964774)
    (s := {2737519983405, 52875722295, 2367569655, 77503635, 2993895, 191367, 495, 27}) (by norm_num)
  · rw [sigma_one_0]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.mem_properDivisors]
  · norm_num

/-- The first boundary integer is semiperfect and therefore is not weird. -/
theorem not_weird_one : ¬ (588559703517797997645 : ℕ).Weird :=
  fun hw => hw.2 pseudoperfect_one

/-- A primitive abundant, pseudoperfect counterexample to lowering 18 to 17. -/
theorem boundary_example_one :
    let n : ℕ := 588559703517797997645
    n < 10^21 ∧ Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.factorization 3 = 17 ∧
    n.primeFactors.card = 6 ∧ n.factorization 1933 = 2 ∧
    (∀ p ∈ n.primeFactors, p ≤ 1933) ∧ n.Pseudoperfect := by
  dsimp only
  refine ⟨by norm_num, ⟨294279851758898998822, by norm_num⟩, abundant_one, primitive_one,
    valuation_one_3, ?_, valuation_one_1933, ?_, pseudoperfect_one⟩
  · rw [prime_factors_one]; decide +kernel
  · intro p hp; rw [prime_factors_one] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega

private theorem coordinates_two (a b c d e f : ℕ) :
    PrimeCoordinates [(3, a), (5, b), (17, c), (131, d), (151, e), (829, f)] := by
  norm_num [PrimeCoordinates, List.pairwise_cons]

private theorem sigma_two_0 :
    (∑ d ∈ (746118080608592159775 : ℕ).divisors, d) = 1492236162463657298688 := by
  have h := divisorSum_eq (coordinates_two 17 2 1 1 1 2)
  change 1492236162463657298688 = ∑ d ∈ (746118080608592159775 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_two_1 :
    (∑ d ∈ (248706026869530719925 : ℕ).divisors, d) = 497412051586737515712 := by
  have h := divisorSum_eq (coordinates_two 16 2 1 1 1 2)
  change 497412051586737515712 = ∑ d ∈ (248706026869530719925 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_two_2 :
    (∑ d ∈ (149223616121718431955 : ℕ).divisors, d) = 288819902412320767488 := by
  have h := divisorSum_eq (coordinates_two 17 1 1 1 1 2)
  change 288819902412320767488 = ∑ d ∈ (149223616121718431955 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_two_3 :
    (∑ d ∈ (43889298859328950575 : ℕ).divisors, d) = 82902009025758738816 := by
  have h := divisorSum_eq (coordinates_two 17 2 0 1 1 2)
  change 82902009025758738816 = ∑ d ∈ (43889298859328950575 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_two_4 :
    (∑ d ∈ (5695557867241161525 : ℕ).divisors, d) = 11304819412603464384 := by
  have h := divisorSum_eq (coordinates_two 17 2 1 0 1 2)
  change 11304819412603464384 = ∑ d ∈ (5695557867241161525 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_two_5 :
    (∑ d ∈ (4941179341778756025 : ℕ).divisors, d) = 9817343174103008544 := by
  have h := divisorSum_eq (coordinates_two 17 2 1 1 0 2)
  change 9817343174103008544 = ∑ d ∈ (4941179341778756025 : ℕ).divisors, d at h
  exact h.symm

private theorem sigma_two_6 :
    (∑ d ∈ (900021810143054475 : ℕ).divisors, d) = 1800041005717194240 := by
  have h := divisorSum_eq (coordinates_two 17 2 1 1 1 1)
  change 1800041005717194240 = ∑ d ∈ (900021810143054475 : ℕ).divisors, d at h
  exact h.symm

private theorem prime_factors_two :
    (746118080608592159775 : ℕ).primeFactors = {3, 5, 17, 131, 151, 829} := by
  have h := coordinate_primeFactors [(3, 17), (5, 2), (17, 1), (131, 1), (151, 1), (829, 2)]
    (coordinates_two 17 2 1 1 1 2).1 (by norm_num)
  change (746118080608592159775 : ℕ).primeFactors = ([3, 5, 17, 131, 151, 829] : List ℕ).toFinset at h
  simpa using h

private theorem valuation_two_3 : (746118080608592159775 : ℕ).factorization 3 = 17 := by
  have h := coordinate_factorization [(3, 17), (5, 2), (17, 1), (131, 1), (151, 1), (829, 2)]
    (coordinates_two 17 2 1 1 1 2).1 3
  change (746118080608592159775 : ℕ).factorization 3 = 17 at h
  exact h

private theorem valuation_two_829 : (746118080608592159775 : ℕ).factorization 829 = 2 := by
  have h := coordinate_factorization [(3, 17), (5, 2), (17, 1), (131, 1), (151, 1), (829, 2)]
    (coordinates_two 17 2 1 1 1 2).1 829
  change (746118080608592159775 : ℕ).factorization 829 = 2 at h
  exact h

theorem abundant_two : (746118080608592159775 : ℕ).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sigma_two_0]
  norm_num

theorem primitive_two : ∀ d ∈ (746118080608592159775 : ℕ).properDivisors, d.Deficient := by
  apply all_proper_deficient (by norm_num)
  intro p hp hd
  have hm : p ∈ (746118080608592159775 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [prime_factors_two] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (248706026869530719925 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_two_1]
    norm_num
  · change (149223616121718431955 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_two_2]
    norm_num
  · change (43889298859328950575 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_two_3]
    norm_num
  · change (5695557867241161525 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_two_4]
    norm_num
  · change (4941179341778756025 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_two_5]
    norm_num
  · change (900021810143054475 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_two_6]
    norm_num

theorem pseudoperfect_two : (746118080608592159775 : ℕ).Pseudoperfect := by
  apply pseudoperfect_of_excess_subset (E := 1246472979138)
    (s := {1190799661725, 55157834925, 500998689, 14420349, 62175, 1275}) (by norm_num)
  · rw [sigma_two_0]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.mem_properDivisors]
  · norm_num

/-- The second boundary integer is semiperfect and therefore is not weird. -/
theorem not_weird_two : ¬ (746118080608592159775 : ℕ).Weird :=
  fun hw => hw.2 pseudoperfect_two

/-- A primitive abundant, pseudoperfect counterexample to lowering 18 to 17. -/
theorem boundary_example_two :
    let n : ℕ := 746118080608592159775
    n < 10^21 ∧ Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧ n.factorization 3 = 17 ∧
    n.primeFactors.card = 6 ∧ n.factorization 829 = 2 ∧
    (∀ p ∈ n.primeFactors, p ≤ 829) ∧ n.Pseudoperfect := by
  dsimp only
  refine ⟨by norm_num, ⟨373059040304296079887, by norm_num⟩, abundant_two, primitive_two,
    valuation_two_3, ?_, valuation_two_829, ?_, pseudoperfect_two⟩
  · rw [prime_factors_two]; decide +kernel
  · intro p hp; rw [prime_factors_two] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega

end OddHighExponent.Boundary
