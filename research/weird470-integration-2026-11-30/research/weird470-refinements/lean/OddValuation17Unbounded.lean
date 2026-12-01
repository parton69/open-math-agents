/-
Three-value classification and sharp cofactor bounds for a structural class of
odd primitive abundant numbers. No absolute upper bound on n is assumed.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
-/
import OddValuation17
import OddValuation17.UnboundedBridge

namespace OddValuation17.Unbounded
open OddHighExponent Finset

/-- Complete classification below the certified three-free-cofactor cap. -/
theorem primitive_abundant_classification {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q)
    (hsmall : n / 3^(n.factorization 3) < 7743524375140) :
    n = 588559703517797997645 ∨ n = 746118080608592159775 ∨
      n = 8777178125762635070955 :=
  classification_of_classifier cofactor_classification odd abundant primitive many
    exp3 hq largest repeated hsmall

/-- Every number in the classified structural slice is pseudoperfect. -/
theorem primitive_abundant_pseudoperfect {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q)
    (hsmall : n / 3^(n.factorization 3) < 7743524375140) : n.Pseudoperfect := by
  obtain h | h | h := primitive_abundant_classification odd abundant primitive many
    exp3 hq largest repeated hsmall
  · subst n
    exact OddHighExponent.Boundary.pseudoperfect_one
  · subst n
    exact OddHighExponent.Boundary.pseudoperfect_two
  · subst n
    exact OddHighExponent.Boundary19.pseudoperfect_three

/-- With at least seven distinct primes, none of the exceptional cofactors is possible. -/
theorem primitive_abundant_seven_primes_cofactor_lower_bound {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 6 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7743524375140 ≤ n / 3^(n.factorization 3) := by
  by_contra! hsmall
  obtain h | h | h := primitive_abundant_classification odd abundant primitive
    (by omega) exp3 hq largest repeated hsmall
  · subst n
    have hc := OddHighExponent.Boundary.boundary_example_one.2.2.2.2.2.1
    omega
  · subst n
    have hc := OddHighExponent.Boundary.boundary_example_two.2.2.2.2.2.1
    omega
  · subst n
    have hc := OddHighExponent.Boundary19.boundary_example_three.2.2.2.2.2.1
    omega

/-- The sharp lower bound for the three-free cofactor when v₃(n)≥18. -/
theorem primitive_abundant_cofactor_lower_bound {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7551810306865 ≤ n / 3^(n.factorization 3) :=
  cofactor_lower_bound_of_classifier cofactor_classification odd abundant primitive
    many exp3 hq largest repeated

/-- Equality in the sharp cofactor bound has exactly one primitive abundant solution. -/
theorem cofactor_lower_bound_eq_iff {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    n / 3^(n.factorization 3) = 7551810306865 ↔ n = 8777178125762635070955 := by
  constructor
  · intro hc
    have hs : n / 3^(n.factorization 3) < 7743524375140 := by omega
    obtain h | h | h := primitive_abundant_classification odd abundant primitive
      many (by omega) hq largest repeated hs
    · subst n
      have hv := OddHighExponent.Boundary.boundary_example_one.2.2.2.2.1
      omega
    · subst n
      have hv := OddHighExponent.Boundary.boundary_example_two.2.2.2.2.1
      omega
    · exact h
  · intro h
    subst n
    have hv := OddHighExponent.Boundary19.boundary_example_three.2.2.2.2.1
    norm_num [hv]

/-- Valuations at least 18 other than 19 satisfy the full search-cap bound. -/
theorem primitive_abundant_cofactor_cap {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hne : n.factorization 3 ≠ 19) (hq : q.Prime)
    (largest : ∀ p ∈ n.primeFactors, p ≤ q) (repeated : 2 ≤ n.factorization q) :
    7743524375140 ≤ n / 3^(n.factorization 3) :=
  cofactor_cap_of_classifier cofactor_classification odd abundant primitive
    many exp3 hne hq largest repeated

/-- The sharp cofactor lower bound expressed as a valuation-sensitive size bound. -/
theorem primitive_abundant_size_lower_bound {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 7551810306865 * 3^(n.factorization 3) ≤ n :=
  size_bound_of_cofactor_bound (primitive_abundant_cofactor_lower_bound odd abundant
    primitive many exp3 hq largest repeated)

/-- Away from valuation 19, the full cofactor cap gives a stronger size bound. -/
theorem primitive_abundant_size_cap {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hne : n.factorization 3 ≠ 19) (hq : q.Prime)
    (largest : ∀ p ∈ n.primeFactors, p ≤ q) (repeated : 2 ≤ n.factorization q) :
    7743524375140 * 3^(n.factorization 3) ≤ n :=
  size_bound_of_cofactor_bound (primitive_abundant_cofactor_cap odd abundant primitive
    many exp3 hne hq largest repeated)

/-- Valuations at least 18 exclude this PAN structural class below 3·10²¹. -/
theorem primitive_abundant_eighteen_size_lower_bound {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 3000000000000158243460 ≤ n := by
  by_cases h19 : n.factorization 3 = 19
  · have hbound := primitive_abundant_size_lower_bound odd abundant primitive many
      exp3 hq largest repeated
    rw [h19] at hbound
    norm_num at hbound
    omega
  · have hpow : 3^18 ≤ 3^(n.factorization 3) :=
      Nat.pow_le_pow_right (by decide : 0<3) exp3
    have hbound := primitive_abundant_size_cap odd abundant primitive many
      exp3 h19 hq largest repeated
    have hscaled := Nat.mul_le_mul_left 7743524375140 hpow
    norm_num at hscaled
    exact hscaled.trans hbound

/-- At valuation at least 20, the same bound holds for every PAN in the structural class. -/
theorem primitive_abundant_twenty_size_lower_bound {n q : ℕ}
    (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 20 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 27000000000001424191140 ≤ n := by
  have hpow : 3^20 ≤ 3^(n.factorization 3) :=
    Nat.pow_le_pow_right (by decide : 0<3) exp3
  have hbound := primitive_abundant_size_cap odd abundant primitive many
    (by omega) (by omega) hq largest repeated
  have hscaled := Nat.mul_le_mul_left 7743524375140 hpow
  norm_num at hscaled
  exact hscaled.trans hbound

/-- The whole three-exception interval is excluded for primitive abundant weird numbers. -/
theorem weird_cofactor_lower_bound {n q : ℕ}
    (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7743524375140 ≤ n / 3^(n.factorization 3) :=
  weird_cofactor_cap_of_classifier cofactor_classification odd hw primitive
    many exp3 hq largest repeated

/-- A size bound for the specified primitive abundant subclass of odd weird numbers. -/
theorem weird_size_lower_bound {n q : ℕ}
    (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 7743524375140 * 3^(n.factorization 3) ≤ n :=
  size_bound_of_cofactor_bound (weird_cofactor_lower_bound odd hw primitive
    many exp3 hq largest repeated)

/-- At valuation at least 20, this structural weird subclass starts above 27·10²¹. -/
theorem weird_twenty_size_lower_bound {n q : ℕ}
    (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 20 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 27000000000001424191140 ≤ n := by
  have hpow : 3^20 ≤ 3^(n.factorization 3) :=
    Nat.pow_le_pow_right (by decide : 0<3) exp3
  have hbound := weird_size_lower_bound odd hw primitive many (by omega) hq largest repeated
  have hscaled := Nat.mul_le_mul_left 7743524375140 hpow
  norm_num at hscaled
  exact hscaled.trans hbound

/-- The structural slice bounded only through the three-free cofactor. -/
def smallCofactorSlice (n : ℕ) : Prop :=
  Odd n ∧ n.Abundant ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧
  5 < n.primeFactors.card ∧ 17 ≤ n.factorization 3 ∧
  n / 3^(n.factorization 3) < 7743524375140 ∧
  ∃ q : ℕ, q.Prime ∧ (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q

/-- The three checked examples exhaust the cofactor-bounded structural slice. -/
theorem small_cofactor_slice_iff (n : ℕ) : smallCofactorSlice n ↔
    n = 588559703517797997645 ∨ n = 746118080608592159775 ∨
      n = 8777178125762635070955 := by
  constructor
  · rintro ⟨odd,abundant,primitive,many,exp3,hsmall,q,hq,largest,repeated⟩
    exact primitive_abundant_classification odd abundant primitive many exp3 hq largest
      repeated hsmall
  · rintro (h | h | h)
    · subst n
      have spec := OddHighExponent.Boundary.boundary_example_one
      dsimp only at spec
      obtain ⟨_bound,odd,abundant,primitive,exp3,many,repeated,largest,_pseudo⟩ := spec
      refine ⟨odd,abundant,primitive,?_,?_,?_,1933,?_,largest,?_⟩
      · omega
      · omega
      · norm_num [exp3]
      · norm_num
      · omega
    · subst n
      have spec := OddHighExponent.Boundary.boundary_example_two
      dsimp only at spec
      obtain ⟨_bound,odd,abundant,primitive,exp3,many,repeated,largest,_pseudo⟩ := spec
      refine ⟨odd,abundant,primitive,?_,?_,?_,829,?_,largest,?_⟩
      · omega
      · omega
      · norm_num [exp3]
      · norm_num
      · omega
    · subst n
      have spec := OddHighExponent.Boundary19.boundary_example_three
      dsimp only at spec
      obtain ⟨_bound,odd,abundant,primitive,exp3,many,repeated,largest,_pseudo⟩ := spec
      refine ⟨odd,abundant,primitive,?_,?_,?_,1871,?_,largest,?_⟩
      · omega
      · omega
      · norm_num [exp3]
      · norm_num
      · omega

/-- The sharp lower bound is attained by the third classified value. -/
theorem sharp_cofactor_bound_attained :
    smallCofactorSlice 8777178125762635070955 ∧
    18 ≤ Nat.factorization 8777178125762635070955 3 ∧
    8777178125762635070955 / 3^(Nat.factorization 8777178125762635070955 3) =
      7551810306865 := by
  have hv := OddHighExponent.Boundary19.boundary_example_three.2.2.2.2.1
  refine ⟨(small_cofactor_slice_iff _).mpr (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · omega
  · norm_num [hv]

end OddValuation17.Unbounded
