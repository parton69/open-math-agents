import SharpModelMaximum

open WeirdAbundance.SharpModelMaximum

#print axioms maximum_certificate
#print axioms strict_unless_nine
#print axioms equality_iff_nine
#print axioms values_at_nine

example (t : ℤ) (ht : 2 ≤ t) :
    368484741360099 * (t ^ 5 + 2 * t ^ 4 + t ^ 3 + t ^ 2 - 1) ^ 3 ≤
      388697347592000 * (t ^ 3 + t ^ 2 + t) ^ 5 := by
  exact maximum_certificate t ht

example (t : ℤ) (ht : 2 ≤ t) :
    368484741360099 * (t ^ 5 + 2 * t ^ 4 + t ^ 3 + t ^ 2 - 1) ^ 3 =
      388697347592000 * (t ^ 3 + t ^ 2 + t) ^ 5 ↔ t = 9 := by
  exact equality_iff_nine t ht
