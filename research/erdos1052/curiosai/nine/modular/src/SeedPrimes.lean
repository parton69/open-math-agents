import TypedPrimes
import KernelRanges

/-! Every numerical prime hint used in the residual computations is certified. -/
namespace OMA.ComponentSearch

def knownHints (hs : List ℕ × List ℕ) := hs.1.all fun p => decide (p ∈ certifiedHintPrimes)

theorem primeList_of_knownHints {hs : List ℕ × List ℕ} (hh : knownHints hs = true) :
    primeList hs.1 := by
  intro p hp
  exact certifiedHintPrimes_prime p (of_decide_eq_true (List.all_eq_true.mp hh p hp))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem known13_range : RangeChecked (fun a => knownHints (data13 a)) 8 265 :=
  rangeChecked_of_all (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem known19_range : RangeChecked (fun a => knownHints (data19 a)) 8 297 :=
  rangeChecked_of_all (by decide +kernel)

end OMA.ComponentSearch
