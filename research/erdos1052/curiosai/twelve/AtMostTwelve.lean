import TwelveTerminalR78f222c054ec
import AtMostElevenAudit

/-! Combine the twelve-component exclusion with the earlier five-value classification. -/
namespace OMA.ComponentSearch

theorem classified_twelve_exact (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.erase 2).card ≤ 12) ↔
      n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000 := by
  constructor
  · rintro ⟨hn, hcard⟩
    have hne := RefinedR78f222c054ec.no_twelve_odd_prime_divisors hn
    exact (classified_eleven_exact n).mp ⟨hn, by omega⟩
  · intro h
    obtain ⟨hn, hcard⟩ := (classified_eleven_exact n).mpr h
    exact ⟨hn, by omega⟩

theorem further_example_has_thirteen_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnew : n ∉ [6, 60, 90, 87360, 146361946186458562560000]) :
    13 ≤ (n.primeFactors.erase 2).card := by
  have lower := new_unitary_perfect_has_twelve_odd hn hnew
  have hne := RefinedR78f222c054ec.no_twelve_odd_prime_divisors hn
  omega

end OMA.ComponentSearch

#print axioms OMA.ComponentSearch.classified_twelve_exact
#print axioms OMA.ComponentSearch.further_example_has_thirteen_odd
