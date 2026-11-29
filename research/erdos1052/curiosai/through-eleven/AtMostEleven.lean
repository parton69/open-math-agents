import AtMostElevenCore
import NoTen
import CountThroughEight

/-! All unitary perfect integers having at most eleven distinct odd prime factors. -/
namespace OMA.ComponentSearch

theorem atMostEleven_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.erase 2).card≤11) ↔ n∈fiveKnown :=
  atMostEleven_of_smaller_rows atMostEight_iff no_ten_odd_prime_divisors n

theorem new_unitary_perfect_has_twelve_odd {n : ℕ} (hp : Erdos1052.IsUnitaryPerfect n)
    (hn : n∉[6,60,90,87360,146361946186458562560000]) : 12≤(n.primeFactors.erase 2).card := by
  by_contra! h
  exact hn ((atMostEleven_iff n).mp ⟨hp,by omega⟩)
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.atMostEleven_iff
#print axioms OMA.ComponentSearch.new_unitary_perfect_has_twelve_odd
