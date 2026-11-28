import Mathlib

/-! Exact arithmetic bridge for the Schinzel-tuple construction in Erdős 396.
Fixed factors may contain arbitrary multiplicities.  For each varying prime,
an integer division identity and a strict rational half-interval suffice. -/

namespace OMA.SchinzelWindow

open Finset

/-- Turn a signed remainder from polynomial long division into a base-power
carry. The integer numerator may have either sign. -/
theorem carry_of_quotient_residue {n B K A R : ℤ}
    (hB : 0 < B) (hK : 0 < K) (he : B*n = A*K+R)
    (hr : B < 2*(A%B)) (hl : -K < 2*R) (hu : 2*R < K) :
    K ≤ 2*(n%K) := by
  let t := n - (A/B)*K
  have hde : B*t = (A%B)*K+R := by
    have h := congrArg (· * K) (Int.emod_add_mul_ediv A B)
    dsimp [t]
    linarith only [he, h]
  have hrem := Int.emod_lt_of_pos A hB
  have hi : 0 ≤ 2*(A%B) - B - 1 := by omega
  have lo : 0 ≤ B - 1 - A%B := by omega
  have htlo : K ≤ 2*t := by
    by_contra! hn
    have hng : 0 < B*(K-2*t) := mul_pos hB (by omega)
    nlinarith only [hde, mul_nonneg hi hK.le, hl, hng]
  have hthi : t < K := by
    by_contra! hn
    have hng : 0 ≤ B*(t-K) := mul_nonneg hB.le (by omega)
    nlinarith only [hde, mul_nonneg lo hK.le, hu, hK, hng]
  have hmod : n%K = t := by
    calc n%K = t%K := by simp [t]
         _ = t := Int.emod_eq_of_lt (by omega) hthi
  rwa [hmod]

/-- Any finite collection of distinct witnessed carry positions contributes
its cardinality to the exact central binomial valuation. -/
theorem carry_card_le {n p : ℕ} (hp : p.Prime) (J : Finset ℕ)
    (hw : ∀ j ∈ J, 0 < j ∧ p^j ≤ 2*(n % p^j)) :
    J.card ≤ n.centralBinom.factorization p := by
  let b := max (J.sup id + 1) (Nat.log p (n+n)+1)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (b := b) (by dsimp [b]; omega)]
  apply card_le_card
  intro j hj
  obtain ⟨hpos,hcar⟩ := hw j hj
  have hsup : j ≤ J.sup id := le_sup (f := id) hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos, by dsimp [b]; omega⟩, by simpa [two_mul] using hcar⟩

/-- A witness from the long division used in a Schinzel tuple pays one
unit of a prime factor in the central binomial coefficient. -/
theorem prime_dvd_of_quotient_residue {n p h : ℕ} {B A R : ℤ}
    (hp : p.Prime) (hh : 0 < h) (hB : 0 < B)
    (he : B*n = A*(p:ℤ)^h+R) (hr : B < 2*(A%B))
    (hl : -(p:ℤ)^h < 2*R) (hu : 2*R < (p:ℤ)^h) :
    p ∣ n.centralBinom := by
  have hcar : p^h ≤ 2*(n % p^h) := by
    exact_mod_cast carry_of_quotient_residue hB (pow_pos (by exact_mod_cast hp.pos) h) he hr hl hu
  have hval := carry_card_le (n := n) hp {h} (by simpa using And.intro hh hcar)
  have one : 1 ≤ n.centralBinom.factorization p := by simpa using hval
  simpa using (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).2 one

/-- A per-shift prime tuple and signed Euclidean remainders certify the
whole original descending factorial. The sets of prime values in different
shifts are disjoint and the fixed part may be any positive integer. -/
theorem window_dvd_of_prime_tuple {n L : ℕ} {B : ℤ} (hB : 0 < B)
    (c : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (fac : ∀ i ∈ range L, n-i = c i * ∏ p ∈ P i, p)
    (sep : (↑(range L) : Set ℕ).PairwiseDisjoint P)
    (fixedpos : (∏ i ∈ range L, c i) ≠ 0)
    (fixed : ∀ p ∈ (∏ i ∈ range L, c i).primeFactors, ∃ J : Finset ℕ,
      (∏ i ∈ range L, c i).factorization p ≤ J.card ∧
      ∀ j ∈ J, 0 < j ∧ p^j ≤ 2*(n % p^j))
    (var : ∀ i ∈ range L, ∀ p ∈ P i, p.Prime ∧ ¬p ∣ (∏ i ∈ range L, c i) ∧
      ∃ (h : ℕ) (A R : ℤ), 0 < h ∧ B*n = A*(p:ℤ)^h+R ∧
        B < 2*(A%B) ∧ -(p:ℤ)^h < 2*R ∧ 2*R < (p:ℤ)^h) :
    n.descFactorial L ∣ n.centralBinom := by
  classical
  let C := ∏ i ∈ range L, c i
  let S := (range L).biUnion P
  have fixedDvd : C ∣ n.centralBinom := by
    apply (Nat.factorization_prime_le_iff_dvd fixedpos (Nat.centralBinom_ne_zero n)).mp
    intro p hp
    by_cases hd : p ∣ C
    · obtain ⟨J,hdemand,hJ⟩ := fixed p (Nat.mem_primeFactors.mpr ⟨hp,hd,fixedpos⟩)
      exact hdemand.trans (carry_card_le hp J hJ)
    · change C.factorization p ≤ _
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  have each (p : ℕ) (hpS : p ∈ S) : p.Prime ∧ ¬p ∣ C ∧ p ∣ n.centralBinom := by
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hpS
    obtain ⟨hp,hnc,h,A,R,hh,he,hr,hl,hu⟩ := var i hi p hpi
    exact ⟨hp,hnc,prime_dvd_of_quotient_residue hp hh hB he hr hl hu⟩
  have cop : C.Coprime (∏ p ∈ S, p) := Nat.coprime_prod_right_iff.mpr fun p hp ↦
    ((each p hp).1.coprime_iff_not_dvd.mpr (each p hp).2.1).symm
  rw [Nat.descFactorial_eq_prod_range, prod_congr rfl fac, prod_mul_distrib,
    ← prod_biUnion sep]
  exact cop.mul_dvd_of_dvd_of_dvd fixedDvd
    (prod_primes_dvd _ (fun p hp ↦ (each p hp).1.prime) fun p hp ↦ (each p hp).2.2)

end OMA.SchinzelWindow

#print axioms OMA.SchinzelWindow.carry_of_quotient_residue
#print axioms OMA.SchinzelWindow.window_dvd_of_prime_tuple
