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

end OddValuation17
