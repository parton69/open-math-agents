import OddHighExponent.Core
namespace OddCofactor15.Boundary
open OddHighExponent Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem deficient_iff_index_lt_two (n : ℕ) (hn : n ≠ 0) :
    n.Deficient ↔ n.abundancyIndex < 2 := by
  rw [Nat.abundancyIndex, div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  norm_cast
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem deficient_of_dvd {m n : ℕ} (hn : n.Deficient) (hm : m ∣ n) :
    m.Deficient := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.pos
  have hm0 : m ≠ 0 := by intro hm0; subst m; simp at hm; exact hn0 hm
  rw [deficient_iff_index_lt_two m hm0]
  exact lt_of_le_of_lt (Nat.abundancyIndex_le_of_dvd hn0 hm)
    ((deficient_iff_index_lt_two n hn0).mp hn)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem deficient_of_sigma_lt {n : ℕ}
    (h : (∑ d ∈ n.divisors, d) < 2*n) : n.Deficient := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  unfold Nat.Deficient
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem pseudoperfect_of_excess_subset {n E : ℕ} (hn : 0 < n)
    (hbalance : (∑ d ∈ n.divisors, d) = 2*n + E)
    {s : Finset ℕ} (hs : s ⊆ n.properDivisors) (hsum : (∑ d ∈ s, d) = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hproper := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hdiff := Finset.sum_sdiff hs (f := fun d => d)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem coordinates (a b c d e f : ℕ) :
    PrimeCoordinates [(3,a),(5,b),(17,c),(23,d),(257,e),(569,f)] := by
  norm_num [PrimeCoordinates, List.pairwise_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_0 :
    (∑ d ∈ (7002360947221253235 : ℕ).divisors, d) = 14004722102562184896 := by
  have h := divisorSum_eq (coordinates 16 1 1 1 1 2)
  change 14004722102562184896 = ∑ d ∈ (7002360947221253235 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_1 :
    (∑ d ∈ (2334120315740417745 : ℕ).divisors, d) = 4668240628556789760 := by
  have h := divisorSum_eq (coordinates 15 1 1 1 1 2)
  change 4668240628556789760 = ∑ d ∈ (2334120315740417745 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_2 :
    (∑ d ∈ (1400472189444250647 : ℕ).divisors, d) = 2334120350427030816 := by
  have h := divisorSum_eq (coordinates 16 0 1 1 1 2)
  change 2334120350427030816 = ∑ d ∈ (1400472189444250647 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_3 :
    (∑ d ∈ (411903585130661955 : ℕ).divisors, d) = 778040116809010272 := by
  have h := divisorSum_eq (coordinates 16 1 0 1 1 2)
  change 778040116809010272 = ∑ d ∈ (411903585130661955 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_4 :
    (∑ d ∈ (304450475966141445 : ℕ).divisors, d) = 583530087606757704 := by
  have h := divisorSum_eq (coordinates 16 1 1 0 1 2)
  change 583530087606757704 = ∑ d ∈ (304450475966141445 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_5 :
    (∑ d ∈ (27246540650666355 : ℕ).divisors, d) = 54281868614582112 := by
  have h := divisorSum_eq (coordinates 16 1 1 1 0 2)
  change 54281868614582112 = ∑ d ∈ (27246540650666355 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_6 :
    (∑ d ∈ (12306434002146315 : ℕ).divisors, d) = 24612792481941120 := by
  have h := divisorSum_eq (coordinates 16 1 1 1 1 1)
  change 24612792481941120 = ∑ d ∈ (12306434002146315 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_factors : (7002360947221253235 : ℕ).primeFactors = {3, 5, 17, 23, 257, 569} := by
  have h := coordinate_primeFactors [(3, 16), (5, 1), (17, 1), (23, 1), (257, 1), (569, 2)] (coordinates 16 1 1 1 1 2).1 (by norm_num)
  change (7002360947221253235 : ℕ).primeFactors = ([3, 5, 17, 23, 257, 569] : List ℕ).toFinset at h
  simpa using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem valuation_3 : (7002360947221253235 : ℕ).factorization 3 = 16 := by
  have h := coordinate_factorization [(3, 16), (5, 1), (17, 1), (23, 1), (257, 1), (569, 2)] (coordinates 16 1 1 1 1 2).1 3
  change (7002360947221253235 : ℕ).factorization 3 = 16 at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem valuation_569 : (7002360947221253235 : ℕ).factorization 569 = 2 := by
  have h := coordinate_factorization [(3, 16), (5, 1), (17, 1), (23, 1), (257, 1), (569, 2)] (coordinates 16 1 1 1 1 2).1 569
  change (7002360947221253235 : ℕ).factorization 569 = 2 at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem abundant : (7002360947221253235 : ℕ).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sigma_0]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem primitive : ∀ d ∈ (7002360947221253235 : ℕ).properDivisors, d.Deficient := by
  apply all_proper_deficient (by norm_num)
  intro p hp hd
  have hm : p ∈ (7002360947221253235 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [prime_factors] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (2334120315740417745 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_1]
    norm_num
  · change (1400472189444250647 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_2]
    norm_num
  · change (411903585130661955 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_3]
    norm_num
  · change (304450475966141445 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_4]
    norm_num
  · change (27246540650666355 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_5]
    norm_num
  · change (12306434002146315 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_6]
    norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pseudoperfect : (7002360947221253235 : ℕ).Pseudoperfect := by
  apply pseudoperfect_of_excess_subset (E := 208119678426)
    (s := {198602985591, 9424043253, 90810693, 1769445, 65535, 3855, 51, 3}) (by norm_num)
  · rw [sigma_0]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.mem_properDivisors]
  · norm_num

/- The lower cofactor bound is attained by this explicit pseudoperfect PAN. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem boundary_example :
    let n : ℕ := 7002360947221253235
    Odd n ∧ n.Abundant ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧
    n.factorization 3 = 16 ∧ n.primeFactors.card = 6 ∧
    n.factorization 569 = 2 ∧ (∀ p ∈ n.primeFactors, p ≤ 569) ∧
    n / 3^(n.factorization 3) = 162668858035 ∧ n.Pseudoperfect := by
  dsimp only
  refine ⟨⟨3501180473610626617, by norm_num⟩, abundant, primitive, valuation_3, ?_, valuation_569,
    ?_, ?_, pseudoperfect⟩
  · rw [prime_factors]; decide +kernel
  · intro p hp
    rw [prime_factors] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · rw [valuation_3]
    norm_num

end OddCofactor15.Boundary
