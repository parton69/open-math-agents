import AtMostEleven

/-! Independent statement audit for the five-number classification. -/
namespace OMA.ComponentSearch

theorem classified_eleven_exact (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.erase 2).card ≤ 11) ↔
      n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000 := by
  simpa [fiveKnown, fourSmall] using atMostEleven_iff n

theorem any_further_example_has_twelve_odd (n : ℕ) (hp : Erdos1052.IsUnitaryPerfect n)
    (h₆ : n ≠ 6) (h₆₀ : n ≠ 60) (h₉₀ : n ≠ 90) (h₈₇₃₆₀ : n ≠ 87360)
    (hWall : n ≠ 146361946186458562560000) : 12 ≤ (n.primeFactors.erase 2).card := by
  apply new_unitary_perfect_has_twelve_odd hp
  simpa using And.intro h₆ (And.intro h₆₀ (And.intro h₉₀ (And.intro h₈₇₃₆₀ hWall)))

#print axioms classified_eleven_exact
#print axioms any_further_example_has_twelve_odd
end OMA.ComponentSearch
