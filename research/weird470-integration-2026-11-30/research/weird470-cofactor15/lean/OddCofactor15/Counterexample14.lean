import OddHighExponent.Core
namespace OddCofactor15.Counterexample14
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
    PrimeCoordinates [(3,a),(5,b),(13,c),(43,d),(157,e),(523,f)] := by
  norm_num [PrimeCoordinates, List.pairwise_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_0 :
    (∑ d ∈ (574093207482232815 : ℕ).divisors, d) = 1148186417145479712 := by
  have h := divisorSum_eq (coordinates 14 1 1 1 1 2)
  change 1148186417145479712 = ∑ d ∈ (574093207482232815 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_1 :
    (∑ d ∈ (191364402494077605 : ℕ).divisors, d) = 382728752369099136 := by
  have h := divisorSum_eq (coordinates 13 1 1 1 1 2)
  change 382728752369099136 = ∑ d ∈ (191364402494077605 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_2 :
    (∑ d ∈ (114818641496446563 : ℕ).divisors, d) = 191364402857579952 := by
  have h := divisorSum_eq (coordinates 14 0 1 1 1 2)
  change 191364402857579952 = ∑ d ∈ (114818641496446563 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_3 :
    (∑ d ∈ (44161015960171755 : ℕ).divisors, d) = 82013315510391408 := by
  have h := divisorSum_eq (coordinates 14 1 0 1 1 2)
  change 82013315510391408 = ∑ d ∈ (44161015960171755 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_4 :
    (∑ d ∈ (13351004825168205 : ℕ).divisors, d) = 26095145844215448 := by
  have h := divisorSum_eq (coordinates 14 1 1 0 1 2)
  change 26095145844215448 = ∑ d ∈ (13351004825168205 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_5 :
    (∑ d ∈ (3656644633644795 : ℕ).divisors, d) = 7267002640161264 := by
  have h := divisorSum_eq (coordinates 14 1 1 1 0 2)
  change 7267002640161264 = ∑ d ∈ (3656644633644795 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sigma_6 :
    (∑ d ∈ (1097692557327405 : ℕ).divisors, d) = 2195377108020096 := by
  have h := divisorSum_eq (coordinates 14 1 1 1 1 1)
  change 2195377108020096 = ∑ d ∈ (1097692557327405 : ℕ).divisors, d at h
  exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_factors : (574093207482232815 : ℕ).primeFactors = {3, 5, 13, 43, 157, 523} := by
  have h := coordinate_primeFactors [(3, 14), (5, 1), (13, 1), (43, 1), (157, 1), (523, 2)] (coordinates 14 1 1 1 1 2).1 (by norm_num)
  change (574093207482232815 : ℕ).primeFactors = ([3, 5, 13, 43, 157, 523] : List ℕ).toFinset at h
  simpa using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem valuation_3 : (574093207482232815 : ℕ).factorization 3 = 14 := by
  have h := coordinate_factorization [(3, 14), (5, 1), (13, 1), (43, 1), (157, 1), (523, 2)] (coordinates 14 1 1 1 1 2).1 3
  change (574093207482232815 : ℕ).factorization 3 = 14 at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem valuation_523 : (574093207482232815 : ℕ).factorization 523 = 2 := by
  have h := coordinate_factorization [(3, 14), (5, 1), (13, 1), (43, 1), (157, 1), (523, 2)] (coordinates 14 1 1 1 1 2).1 523
  change (574093207482232815 : ℕ).factorization 523 = 2 at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem abundant : (574093207482232815 : ℕ).Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sigma_0]
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem primitive : ∀ d ∈ (574093207482232815 : ℕ).properDivisors, d.Deficient := by
  apply all_proper_deficient (by norm_num)
  intro p hp hd
  have hm : p ∈ (574093207482232815 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by norm_num⟩
  rw [prime_factors] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · change (191364402494077605 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_1]
    norm_num
  · change (114818641496446563 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_2]
    norm_num
  · change (44161015960171755 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_3]
    norm_num
  · change (13351004825168205 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_4]
    norm_num
  · change (3656644633644795 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_5]
    norm_num
  · change (1097692557327405 : ℕ).Deficient
    apply deficient_of_sigma_lt
    rw [sigma_6]
    norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pseudoperfect : (574093207482232815 : ℕ).Pseudoperfect := by
  apply pseudoperfect_of_excess_subset (E := 2181014082)
    (s := {2065502205, 114259815, 1231665, 20397}) (by norm_num)
  · rw [sigma_0]
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      norm_num [Nat.mem_properDivisors]
  · norm_num

/- The valuation threshold cannot be lowered to14 for the same cofactor bound. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem boundary_example :
    let n : ℕ := 574093207482232815
    Odd n ∧ n.Abundant ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧
    n.factorization 3 = 14 ∧ n.primeFactors.card = 6 ∧
    n.factorization 523 = 2 ∧ (∀ p ∈ n.primeFactors, p ≤ 523) ∧
    n / 3^(n.factorization 3) = 120028628135 ∧ n.Pseudoperfect := by
  dsimp only
  refine ⟨⟨287046603741116407, by norm_num⟩, abundant, primitive, valuation_3, ?_, valuation_523,
    ?_, ?_, pseudoperfect⟩
  · rw [prime_factors]; decide +kernel
  · intro p hp
    rw [prime_factors] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · rw [valuation_3]
    norm_num

end OddCofactor15.Counterexample14
