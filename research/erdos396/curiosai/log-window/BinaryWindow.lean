import Mathlib

/-! Arithmetic for the transition at the binary capacity of a descending window. -/

namespace OMA.LogWindow

/-- A Kummer carry at level j for n choose k places a multiple of p^j
among the last k positive integers through n. -/
theorem multiple_in_window_of_carry {n k q : ℕ} (hk : k ≤ n) (hq : 0 < q)
    (carry : q ≤ k % q + (n-k) % q) :
    n % q < k ∧ q ∣ n - (n % q) := by
  have h1 := Nat.mod_lt k hq
  have h2 := Nat.mod_lt (n-k) hq
  have min := Nat.mod_le k q
  have heq : n % q = (k % q + (n-k) % q) % q := by
    conv_lhs => rw [show n=k+(n-k) by omega, Nat.add_mod]
  have hs : k % q + (n-k) % q - q < q := by omega
  rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt hs] at heq
  constructor
  · omega
  · exact ⟨n/q, by have := Nat.mod_add_div n q; omega⟩

/-- Uniform upper bound for the extra valuation supplied by a binomial coefficient. -/
theorem choose_valuation_le_window_max {n k p M : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (bound : ∀ h < k, (n-h).factorization p ≤ M) :
    (n.choose k).factorization p ≤ M := by
  classical
  rw [Nat.factorization_choose hp hk (Nat.lt_succ_self _)]
  suffices h : (Finset.Ico 1 (Nat.log p n+1)).filter
      (fun j => p^j ≤ k % p^j + (n-k) % p^j) ⊆ Finset.Icc 1 M by
    simpa using Finset.card_le_card h
  intro j hj
  obtain ⟨hmem,hcarry⟩ := Finset.mem_filter.mp hj
  obtain ⟨hlt,hd⟩ := multiple_in_window_of_carry hk (pow_pos hp.pos j) hcarry
  have hpos : n - n % p^j ≠ 0 := by omega
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hmem).1,
    ((hp.pow_dvd_iff_le_factorization hpos).mp hd).trans (bound _ hlt)⟩

/-- The factorial bound and the maximum valuation bound for an entire window. -/
theorem window_bounds {n k p M : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (bound : ∀ h < k, (n-h).factorization p ≤ M) :
    k.factorial.factorization p ≤ (n.descFactorial k).factorization p ∧
    (n.descFactorial k).factorization p ≤ k.factorial.factorization p + M := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.choose_ne_zero hk),
    Finsupp.add_apply]
  exact ⟨by omega, Nat.add_le_add_left (choose_valuation_le_window_max hp hk bound) _⟩

private theorem factorial_two (n : ℕ) :
    n.factorial.factorization 2 + ((2:ℕ).digits n).sum = n := by
  have e := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  have := Nat.digit_sum_le 2 n
  simp only [Nat.reduceSub,one_mul] at e
  omega

/-- Legendre's exact digit-sum identity for a descending factorial. -/
theorem binary_window {n k : ℕ} (hk : k ≤ n) :
    (n.descFactorial k).factorization 2 + ((2:ℕ).digits n).sum =
      k + ((2:ℕ).digits (n-k)).sum := by
  have h := congrArg (fun z : ℕ => z.factorization 2) (Nat.factorial_mul_descFactorial hk)
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.descFactorial_pos.mpr hk).ne', Finsupp.add_apply] at h
  have g1 := factorial_two n
  have g2 := factorial_two (n-k)
  omega

/-- Binary central-binomial valuation, derived using only elementary factorial identities. -/
theorem binary_central (n : ℕ) : n.centralBinom.factorization 2 = ((2:ℕ).digits n).sum := by
  have f := Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
  rw [show 2*n-n=n by omega] at f
  change n.centralBinom * n.factorial * n.factorial = _ at f
  have h := congrArg (fun z : ℕ => z.factorization 2) f
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero n), Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
    Finsupp.add_apply, Nat.factorization_factorial_mul Nat.prime_two] at h
  have := factorial_two n
  omega

/-- Binary affordability of the actual powered descending product has no factorials. -/
theorem binary_test_iff {n k : ℕ} (A : ℕ) (hk : k ≤ n) :
    ((n.descFactorial k)^A).factorization 2 ≤ n.centralBinom.factorization 2 ↔
    A*k + A*((2:ℕ).digits (n-k)).sum ≤ (A+1)*((2:ℕ).digits n).sum := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, binary_central, Nat.add_mul, one_mul]
  have e := congrArg (fun v : ℕ => A*v) (binary_window hk)
  simp only [Nat.mul_add] at e
  omega

end OMA.LogWindow

#print axioms OMA.LogWindow.window_bounds
#print axioms OMA.LogWindow.binary_test_iff
