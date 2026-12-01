import OddCofactor15.Minimum

-- These statements spell out every structural condition instead of relying on an alias.
example : IsLeast
    {m : ℕ | ∃ n q : ℕ,
      Odd n ∧ n.Abundant ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧
      5 < n.primeFactors.card ∧ 15 ≤ n.factorization 3 ∧ q.Prime ∧
      (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q ∧
      m = n / 3^(n.factorization 3)}
    162668858035 := OddCofactor15.sharp_cofactor_minimum

example : ∀ n q : ℕ, Odd n → n.Weird →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    5 < n.primeFactors.card → 15 ≤ n.factorization 3 → q.Prime →
    (∀ p ∈ n.primeFactors, p ≤ q) → 2 ≤ n.factorization q →
    162668858035 < n / 3^(n.factorization 3) :=
  @OddCofactor15.weird_cofactor_strict_lower_bound

example : ∀ n : ℕ, n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    (n / 3^(n.factorization 3) = 162668858035 ↔ n = 7002360947221253235) :=
  @OddCofactor15.cofactor_eq_minimum_iff

example : ∃ n q : ℕ, Odd n ∧ n.Abundant ∧
    (∀ d ∈ n.properDivisors, d.Deficient) ∧
    n.factorization 3 = 14 ∧ 5 < n.primeFactors.card ∧ q.Prime ∧
    (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q ∧
    n / 3^(n.factorization 3) < 162668858035 ∧ n.Pseudoperfect :=
  OddCofactor15.valuation14_counterexample
