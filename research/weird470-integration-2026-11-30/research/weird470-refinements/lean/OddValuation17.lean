import OddValuation17.Certificate192
import OddValuation17.Bridge

/-!
Complete classification of the high-three-exponent primitive-abundant slice.
The finite certificate proves a three-value cofactor list. The checked A18
exclusion forces valuation exactly 17; one listed number is deficient, leaving
exactly the two previously certified primitive abundant, pseudoperfect values.
-/

namespace OddValuation17
open OddHighExponent Finset

/-- There is no small cofactor in the abundance window forced by v₃≥17 outside the exceptional set,
with at least five distinct odd prime factors and a repeated largest prime. -/
theorem cofactor_outside_impossible (xs : Coordinates) (ht : TailFits 5 xs)
    (hl : LastRepeated xs) (hlen : 5≤xs.length) :
    ¬Admissible (number xs) (divisorSum xs) := by
  let r := xs.length
  have hr : xs.length=r := rfl
  have low : 5≤r := hlen
  by_cases high : 11≤r
  · have m := (tailMinimum_mono_length (p:=5) (by decide) high).trans
      (by simpa only [←hr] using tailMinimum_le_number ht hl)
    have cap : 7743524375140 ≤ number xs := by
      have val : 7743524375140≤tailMinimum 5 11 := by decide +kernel
      exact val.trans m
    intro h
    exact h.1.2.1.not_ge cap
  · have upper : r≤10 := by omega
    have cases : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
    rcases cases with h|h|h|h|h|h
    · simpa only [one_mul] using no_admissible5 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible6 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible7 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible8 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible9 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible10 xs (by decide) ht (hr.trans h) hl


/-- Every cofactor in the valuation-17 window belongs to the explicit list. -/
theorem cofactor_classification (xs : Coordinates) (ht : TailFits 5 xs)
    (hl : LastRepeated xs) (hlen : 5 ≤ xs.length)
    (hw : Window (number xs) (divisorSum xs)) : number xs ∈ exceptionCofactors := by
  by_contra hnot
  exact cofactor_outside_impossible xs ht hl hlen ⟨hw,hnot⟩

/-- The complete two-value classification of the specified primitive-abundant slice. -/
theorem primitive_abundant_classification {n q : ℕ}
    (bound : n < 10^21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    n = 588559703517797997645 ∨ n = 746118080608592159775 :=
  primitive_abundant_classification_of_classifier cofactor_classification
    bound odd abundant primitive many exp3 hq largest repeated

/-- Both surviving primitive abundant numbers are pseudoperfect. -/
theorem primitive_abundant_pseudoperfect {n q : ℕ}
    (bound : n < 10^21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : n.Pseudoperfect := by
  obtain h | h := primitive_abundant_classification bound odd abundant
    primitive many exp3 hq largest repeated
  · subst n
    exact OddHighExponent.Boundary.pseudoperfect_one
  · subst n
    exact OddHighExponent.Boundary.pseudoperfect_two

/-- No odd weird number can belong to this primitive-abundant slice. -/
theorem no_odd_primitive_weird_high_three {n q : ℕ}
    (bound : n < 10^21) (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : False :=
  no_primitive_weird_of_classifier cofactor_classification
    bound odd hw primitive many exp3 hq largest repeated


/-- The full structural slice, with existence of its repeated largest prime explicit. -/
def highThreeSlice (n : ℕ) : Prop :=
  n < 10^21 ∧ Odd n ∧ n.Abundant ∧
  (∀ d ∈ n.properDivisors, d.Deficient) ∧
  5 < n.primeFactors.card ∧ 17 ≤ n.factorization 3 ∧
  ∃ q : ℕ, q.Prime ∧ (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q

/-- The two previously certified examples are exactly the whole structural slice. -/
theorem high_three_slice_iff (n : ℕ) : highThreeSlice n ↔
    n = 588559703517797997645 ∨ n = 746118080608592159775 := by
  constructor
  · rintro ⟨bound,odd,abundant,primitive,many,exp3,q,hq,largest,repeated⟩
    exact primitive_abundant_classification bound odd abundant primitive many exp3 hq
      largest repeated
  · rintro (h | h)
    · subst n
      have spec := OddHighExponent.Boundary.boundary_example_one
      dsimp only at spec
      obtain ⟨bound,odd,abundant,primitive,exp3,many,repeated,largest,_pseudo⟩ := spec
      refine ⟨bound,odd,abundant,primitive,?_,?_,1933,?_,largest,?_⟩
      · omega
      · omega
      · norm_num
      · omega
    · subst n
      have spec := OddHighExponent.Boundary.boundary_example_two
      dsimp only at spec
      obtain ⟨bound,odd,abundant,primitive,exp3,many,repeated,largest,_pseudo⟩ := spec
      refine ⟨bound,odd,abundant,primitive,?_,?_,829,?_,largest,?_⟩
      · omega
      · omega
      · norm_num
      · omega

end OddValuation17
