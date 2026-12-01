import OddCofactor15.Bridge
import OddCofactor15.Boundary
import OddCofactor15.Counterexample14

namespace OddCofactor15

/-- Primitive abundant integers cannot be distinct multiples of each other. -/
theorem abundant_divisor_eq {n N : ℕ} (hn : n.Abundant) (hN : N.Abundant)
    (primitive : ∀ d ∈ N.properDivisors, d.Deficient) (hd : n ∣ N) : n = N := by
  have hle := Nat.le_of_dvd hN.pos hd
  by_contra hne
  have hlt : n < N := by omega
  exact (not_lt_of_gt hn) (primitive n (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩))

/-- The abundant primitive member of a fixed power-of-three chain is unique. -/
theorem primitive_same_cofactor {n N m a b : ℕ} (hnEq : n = 3^a*m)
    (hNEq : N = 3^b*m) (hn : n.Abundant) (hN : N.Abundant)
    (hpn : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpN : ∀ d ∈ N.properDivisors, d.Deficient) : n = N := by
  rcases le_total a b with h | h
  · apply abundant_divisor_eq hn hN hpN
    rw [hnEq, hNEq]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 3 h) m
  · symm
    apply abundant_divisor_eq hN hn hpn
    rw [hnEq, hNEq]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 3 h) m

/-- The minimum cofactor has a unique primitive abundant representative. -/
theorem cofactor_eq_minimum_iff {n : ℕ} (hn : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) :
    n / 3^(n.factorization 3) = 162668858035 ↔ n = 7002360947221253235 := by
  constructor
  · intro hm
    have heq : n = 3^(n.factorization 3)*162668858035 := by
      calc
        n = 3^(n.factorization 3)*(n / 3^(n.factorization 3)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)).symm
        _ = 3^(n.factorization 3)*162668858035 := by rw [hm]
    exact primitive_same_cofactor heq (by norm_num :
      7002360947221253235 = 3^16*162668858035) hn Boundary.abundant hp Boundary.primitive
  · intro heq
    subst n
    obtain ⟨_, _, _, _, _, _, _, hm, _⟩ := Boundary.boundary_example
    exact hm

/-- The immediate valuation-at-least-sixteen specialization. -/
theorem cofactor_lower_bound16 {n q : ℕ} (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 16 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    162668858035 ≤ n / 3^(n.factorization 3) :=
  cofactor_lower_bound odd abundant primitive many (by omega) hq largest repeated

/-- A weird integer in this primitive-abundant slice cannot attain the minimum. -/
theorem weird_cofactor_strict_lower_bound {n q : ℕ} (odd : Odd n) (hw : n.Weird)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (many : 5 < n.primeFactors.card) (exp3 : 15 ≤ n.factorization 3)
    (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) :
    162668858035 < n / 3^(n.factorization 3) := by
  have hlo := cofactor_lower_bound odd hw.1 primitive many exp3 hq largest repeated
  by_contra! hhi
  have heq := (cofactor_eq_minimum_iff hw.1 primitive).mp (Nat.le_antisymm hhi hlo)
  subst n
  exact hw.2 Boundary.pseudoperfect

/-- Cofactors of the complete structural slice, without an upper bound on n. -/
def highValuationCofactors : Set ℕ := {m | ∃ n q : ℕ,
  Odd n ∧ n.Abundant ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧
  5 < n.primeFactors.card ∧ 15 ≤ n.factorization 3 ∧ q.Prime ∧
  (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q ∧
  m = n / 3^(n.factorization 3)}

/-- Both the lower bound and its attainment, as one exact minimum statement. -/
theorem sharp_cofactor_minimum : IsLeast highValuationCofactors 162668858035 := by
  constructor
  · obtain ⟨ho, ha, hp, hv, hc, hr, hmax, hm, _⟩ := Boundary.boundary_example
    refine ⟨7002360947221253235, 569, ho, ha, hp, ?_, ?_, ?_, hmax, ?_, hm.symm⟩
    · omega
    · omega
    · norm_num
    · omega
  · rintro m ⟨n, q, ho, ha, hp, hc, hv, hq, hmax, hr, hm⟩
    rw [hm]
    exact cofactor_lower_bound ho ha hp hc hv hq hmax hr

/-- Lowering the valuation threshold to fourteen would make the bound false. -/
theorem valuation14_counterexample : ∃ n q : ℕ,
    Odd n ∧ n.Abundant ∧ (∀ d ∈ n.properDivisors, d.Deficient) ∧
    n.factorization 3 = 14 ∧ 5 < n.primeFactors.card ∧ q.Prime ∧
    (∀ p ∈ n.primeFactors, p ≤ q) ∧ 2 ≤ n.factorization q ∧
    n / 3^(n.factorization 3) < 162668858035 ∧ n.Pseudoperfect := by
  obtain ⟨ho, ha, hp, hv, hc, hr, hmax, hm, hs⟩ := Counterexample14.boundary_example
  refine ⟨574093207482232815, 523, ho, ha, hp, hv, ?_, ?_, hmax, ?_, ?_, hs⟩
  · omega
  · norm_num
  · omega
  · rw [hm]
    norm_num

end OddCofactor15
