import SeedPrimes
import SeedChecks13
import SeedChecks19
import EvenConclusion

/-! Unitary perfect numbers cannot have exactly nine distinct odd prime divisors. -/
namespace OMA.ComponentSearch

theorem no_nine_odd_prime_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≠ 9 := by
  apply no_nine_of_seedObstructions _ _ hn
  · intro a hlo hhi
    exact ⟨data13 a,standardGuess,primeList_of_knownHints (known13_range a hlo (by omega)),
      checks13_all a hlo (by omega)⟩
  · intro a hlo hhi
    exact ⟨data19 a,standardGuess,primeList_of_knownHints (known19_range a hlo (by omega)),
      checks19_all a hlo (by omega)⟩

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.no_nine_odd_prime_divisors
