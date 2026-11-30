/-
The cofactor bounds for primitive weird numbers in the usual divisor-minimal sense.
This reuses the proved pseudoperfect-multiple lemma from IannucciBound and the
new finite classification. Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
-/
import OddValuation17Unbounded
import IannucciBound

namespace OddValuation17.PrimitiveWeird
open Finset

/-- Pseudoperfectness passes from a divisor to a positive multiple. -/
theorem pseudoperfect_of_dvd {d n : ℕ} (hd : d.Pseudoperfect)
    (hdiv : d ∣ n) (hn : 0 < n) : n.Pseudoperfect := by
  obtain ⟨c, rfl⟩ := hdiv
  have hc : 0 < c := Nat.pos_of_mul_pos_left hn
  simpa only [Nat.mul_comm] using WeirdAbundance.pseudoperfect_mul hd hc

/-- A weird number without proper weird divisors has only deficient proper divisors. -/
theorem all_proper_divisors_deficient {n : ℕ} (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, ¬ d.Weird) :
    ∀ d ∈ n.properDivisors, d.Deficient := by
  intro d hd
  have dp := Nat.pos_of_mem_properDivisors hd
  have hdvd := (Nat.mem_properDivisors.mp hd).1
  rcases Nat.deficient_or_perfect_or_abundant dp.ne with hdef | hab | hperfect
  · exact hdef
  · have hpseudo : d.Pseudoperfect := by
      by_contra hnot
      exact primitive d hd ⟨hab, hnot⟩
    exact False.elim (hw.2 (pseudoperfect_of_dvd hpseudo hdvd hw.pos))
  · exact False.elim (hw.2 (pseudoperfect_of_dvd hperfect.pseudoperfect hdvd hw.pos))

/-- The two standard primitive formulations agree for weird numbers. -/
theorem primitive_weird_iff (n : ℕ) :
    (n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird) ↔
      (n.Weird ∧ ∀ d ∈ n.properDivisors, d.Deficient) := by
  constructor
  · rintro ⟨hw, hprimitive⟩
    exact ⟨hw, all_proper_divisors_deficient hw hprimitive⟩
  · rintro ⟨hw, hdef⟩
    refine ⟨hw, ?_⟩
    intro d hd hwd
    exact (not_lt_of_gt hwd.1) (hdef d hd)

/-- A cofactor lower bound for odd primitive weird numbers with repeated largest prime. -/
theorem cofactor_lower_bound {n q : ℕ} (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, ¬ d.Weird)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    7743524375140 ≤ n / 3^(n.factorization 3) :=
  OddValuation17.Unbounded.weird_cofactor_lower_bound odd hw
    (all_proper_divisors_deficient hw primitive) many exp3 hq largest repeated

/-- The valuation-sensitive size lower bound uses divisor-minimal weirdness explicitly. -/
theorem size_lower_bound {n q : ℕ} (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, ¬ d.Weird)
    (many : 5 < n.primeFactors.card) (exp3 : 17 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 7743524375140 * 3^(n.factorization 3) ≤ n :=
  OddValuation17.Unbounded.size_bound_of_cofactor_bound
    (cofactor_lower_bound odd hw primitive many exp3 hq largest repeated)

/-- The corresponding valuation-18 exclusion is above 3·10²¹. -/
theorem eighteen_size_lower_bound {n q : ℕ} (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, ¬ d.Weird)
    (many : 5 < n.primeFactors.card) (exp3 : 18 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 3000000000000158243460 ≤ n :=
  OddValuation17.Unbounded.primitive_abundant_eighteen_size_lower_bound odd hw.1
    (all_proper_divisors_deficient hw primitive) many exp3 hq largest repeated

/-- The corresponding valuation-20 exclusion is above 27·10²¹. -/
theorem twenty_size_lower_bound {n q : ℕ} (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, ¬ d.Weird)
    (many : 5 < n.primeFactors.card) (exp3 : 20 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) : 27000000000001424191140 ≤ n :=
  OddValuation17.Unbounded.weird_twenty_size_lower_bound odd hw
    (all_proper_divisors_deficient hw primitive) many exp3 hq largest repeated

end OddValuation17.PrimitiveWeird
