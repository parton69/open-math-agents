import Through13
/-! Fresh fidelity and axiom audit against the unmodified original definition of Erdős 1052. -/
theorem Through13Audit.explicit : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 ≤ 13 → n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 :=
  OMA.ComponentSearch.classify_thirteen
#print axioms Through13Audit.explicit
#print axioms OMA.ComponentSearch.exclude_twelve
#print axioms FixedDyadic.check_a13
