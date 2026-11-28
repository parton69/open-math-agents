import SeedData
/-! Joins independently checked finite intervals without evaluating their interiors again. -/
namespace OMA.ComponentSearch

def standardGuess (k _ P Q : ℕ) := upper k P Q + 1

def RangeChecked (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → f a = true

theorem rangeChecked_of_all {f : ℕ → Bool} {lo hi : ℕ}
    (ha : (List.range' lo (hi-lo)).all f = true) : RangeChecked f lo hi := by
  intro a h1 h2
  exact List.all_eq_true.mp ha a (List.mem_range'_1.mpr ⟨h1,by omega⟩)

theorem rangeChecked_join {f : ℕ → Bool} {lo mid hi : ℕ}
    (a : RangeChecked f lo mid) (b : RangeChecked f mid hi) : RangeChecked f lo hi := by
  intro x h1 h2
  by_cases hx : x < mid
  · exact a x h1 hx
  · exact b x (by omega) h2

def check19 (a : ℕ) := seedCheck standardGuess 19 133 128 a (data19 a)
def check13 (a : ℕ) := seedCheck standardGuess 13 65 64 a (data13 a)

end OMA.ComponentSearch
