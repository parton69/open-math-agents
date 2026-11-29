import Mathlib

/-! A strict high digit creates one carry, and a strict low digit never
creates a carry even when the lower digits do. This gives the exact
Kummer valuation for the dominant repeated-prime digit pattern. -/

namespace CurioSAI.RepeatedDigits

open Finset

private theorem residue_from_digit (n p j : ℕ) (hp : 0 < p) :
    n % p ^ (j + 1) = p ^ j * ((n / p ^ j) % p) + n % p ^ j := by
  let q := p ^ j
  let d := (n / q) % p
  let r := n % q
  have hq : 0 < q := pow_pos hp _
  have hrem : q * d + r < q * p := by
    have h1 : r < q := Nat.mod_lt _ hq
    have h2 : d < p := Nat.mod_lt _ hp
    have h3 : q * (d + 1) ≤ q * p := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  have split : n = (q * p) * (n / q / p) + (q * d + r) := by
    calc
      n = q * (n / q) + r := (Nat.div_add_mod _ _).symm
      _ = q * (p * (n / q / p) + d) + r := by
        conv_lhs => arg 1; arg 2; rw [← Nat.div_add_mod (n / q) p]
      _ = _ := by ring
  change n % p ^ (j + 1) = q * d + r
  rw [pow_succ]
  change n % (q * p) = q * d + r
  conv_lhs => rw [split]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

private theorem high_forces_carry {n p j : ℕ} (hp : 0 < p)
    (high : p ≤ 2 * ((n / p ^ j) % p)) : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
  rw [residue_from_digit n p j hp, pow_succ]
  have hd := Nat.mul_le_mul_left (p ^ j) high
  nlinarith only [hd, Nat.zero_le (n % p ^ j)]

private theorem strict_low_stops_carry {n p j : ℕ} (hp : 0 < p)
    (low : 2 * ((n / p ^ j) % p) + 2 ≤ p) : 2 * (n % p ^ (j + 1)) < p ^ (j + 1) := by
  rw [residue_from_digit n p j hp, pow_succ]
  have hd := Nat.mul_le_mul_left (p ^ j) low
  have hr := Nat.mod_lt n (pow_pos hp j)
  nlinarith only [hd, hr]

/-- Without the equality digit, each high digit contributes exactly one carry. -/
theorem factorization_eq_high_count {n p l : ℕ} (hp : p.Prime) (hn : n < p ^ l)
    (strict : ∀ j < l,
      p ≤ 2 * ((n / p ^ j) % p) ∨ 2 * ((n / p ^ j) % p) + 2 ≤ p) :
    n.centralBinom.factorization p = ((range l).filter fun j => p ≤ 2 * ((n / p ^ j) % p)).card := by
  by_cases hnz : n = 0
  · simp [hnz, hp.ne_zero]
  have hlog : Nat.log p (n + n) < l + 1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ]
    have h2 := Nat.mul_le_mul_left (p ^ l) hp.two_le
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hset : ((Ico 1 (l + 1)).filter fun j => p ^ j ≤ n % p ^ j + n % p ^ j) =
      ((range l).filter fun j => p ≤ 2 * ((n / p ^ j) % p)).image Nat.succ := by
    ext j
    simp only [mem_filter, mem_Ico, mem_image, mem_range, ← two_mul]
    constructor
    · rintro ⟨⟨hj1, hjl⟩, hc⟩
      have hminus : j - 1 + 1 = j := by omega
      have hlt : j - 1 < l := by omega
      rcases strict (j - 1) hlt with hi | lo
      · exact ⟨j - 1, ⟨hlt, hi⟩, hminus⟩
      · have hno := strict_low_stops_carry hp.pos lo
        rw [hminus] at hno
        omega
    · rintro ⟨j, ⟨hj, hi⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, high_forces_carry hp.pos hi⟩
  rw [hset, card_image_of_injective _ Nat.succ_injective]

/-- The dominant digit pattern for a failed repeated prime power. -/
theorem factorization_eq_one_of_one_high {n p l k : ℕ} (hp : p.Prime) (hn : n < p ^ l)
    (hk : k < l) (high : p ≤ 2 * ((n / p ^ k) % p))
    (low : ∀ j < l, j ≠ k → 2 * ((n / p ^ j) % p) + 2 ≤ p) :
    n.centralBinom.factorization p = 1 := by
  rw [factorization_eq_high_count hp hn (fun j hj => by
    by_cases e : j = k
    · exact Or.inl (e.symm ▸ high)
    · exact Or.inr (low j hj e))]
  have hset : ((range l).filter fun j => p ≤ 2 * ((n / p ^ j) % p)) = {k} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · intro h
      by_contra! ne
      have hlow := low j h.1 ne
      omega
    · rintro rfl
      exact ⟨hk, high⟩
  rw [hset, card_singleton]

/-- Count words with a given number of strictly high digits in base `2*h+1`. -/
theorem strict_high_words_card (h l e : ℕ) :
    let words : Finset (Fin l → ℕ) := ((univ : Finset (Fin l)).powersetCard e).biUnion fun H =>
      Fintype.piFinset fun j => if j ∈ H then Ico (h + 1) (2 * h + 1) else range h
    words.card = l.choose e * h ^ l := by
  classical
  intro words
  let choices (H : Finset (Fin l)) (j : Fin l) :=
    if j ∈ H then Ico (h + 1) (2 * h + 1) else range h
  change (((univ : Finset (Fin l)).powersetCard e).biUnion fun H =>
    Fintype.piFinset (choices H)).card = _
  rw [card_biUnion]
  · have hsize (H : Finset (Fin l)) (j : Fin l) : (choices H j).card = h := by
      by_cases hj : j ∈ H
      · simpa [choices, hj, Nat.card_Ico] using (show 2 * h + 1 - (h + 1) = h by omega)
      · simp [choices, hj]
    simp [Fintype.card_piFinset, hsize, card_powersetCard]
  · intro H _ I _ hne
    apply Finset.disjoint_left.mpr
    intro d hH hI
    apply hne
    ext j
    have Hword := Fintype.mem_piFinset.mp hH j
    have Iword := Fintype.mem_piFinset.mp hI j
    constructor
    · intro hj
      by_contra! hn
      have high : d j ∈ Ico (h + 1) (2 * h + 1) := by simpa [choices, hj] using Hword
      have low : d j ∈ range h := by simpa [choices, hn] using Iword
      have := (mem_Ico.mp high).1
      have := mem_range.mp low
      omega
    · intro hj
      by_contra! hn
      have high : d j ∈ Ico (h + 1) (2 * h + 1) := by simpa [choices, hj] using Iword
      have low : d j ∈ range h := by simpa [choices, hn] using Hword
      have := (mem_Ico.mp high).1
      have := mem_range.mp low
      omega

end CurioSAI.RepeatedDigits

#print axioms CurioSAI.RepeatedDigits.factorization_eq_one_of_one_high
#print axioms CurioSAI.RepeatedDigits.factorization_eq_high_count
#print axioms CurioSAI.RepeatedDigits.strict_high_words_card
