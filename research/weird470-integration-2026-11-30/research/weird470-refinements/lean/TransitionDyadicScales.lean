import OddDyadicScales

/-!
# Dyadic scales at even-to-odd square-root transitions

There are arbitrarily large dyadic squares `X = 4^j` and even integers `K`
with `6K² + 6K + 2 ≤ X ≤ 6K(K+2)`. These sharpen the rounding margins in
Melfi's prime-pair construction enough to use `6 gap (gap-2) ≤ p`.

The scaled square roots have binary recurrence `K' = 2K` or `2K+1`.
Neither their even terms nor their odd terms can be eventually absent:
otherwise a positive integer square defect grows quadratically while its
rounding bound grows only linearly. Thus even-to-odd transitions occur
arbitrarily late. The lower bound comes from the next odd root; the upper
bound uses `4^j ≡ 0 (mod 8)` and evenness of the current root.
-/

namespace WeirdResearchTransition

open WeirdResearchEndpoint

lemma six_sqrt_unique {x k : ℕ}
    (low : 6*k^2 ≤ x) (high : x < 6*(k+1)^2) :
    k = Nat.sqrt (x/6) := by
  obtain ⟨hl, hh⟩ := six_sqrt_bounds x
  apply Nat.le_antisymm
  · by_contra! h
    have hs := Nat.pow_le_pow_left (show Nat.sqrt (x/6)+1 ≤ k by omega) 2
    nlinarith
  · by_contra! h
    have hs := Nat.pow_le_pow_left (show k+1 ≤ Nat.sqrt (x/6) by omega) 2
    nlinarith

lemma six_sqrt_double (j : ℕ) :
    2 * Nat.sqrt (4^j/6) ≤ Nat.sqrt (4^(j+1)/6) ∧
      Nat.sqrt (4^(j+1)/6) < 2 * Nat.sqrt (4^j/6)+2 := by
  obtain ⟨hlo, hhi⟩ := six_sqrt_bounds (4^j)
  obtain ⟨hnlo, hnhi⟩ := six_sqrt_bounds (4^(j+1))
  have hnlo' : 6*(Nat.sqrt (4^(j+1)/6))^2 ≤ 4^j*4 :=
    hnlo.trans_eq (pow_succ 4 j)
  have hnhi' : 4^j*4 < 6*(Nat.sqrt (4^(j+1)/6)+1)^2 :=
    (pow_succ 4 j).symm.trans_lt hnhi
  constructor
  · by_contra! h
    have hs := Nat.pow_le_pow_left
      (show Nat.sqrt (4^(j+1)/6)+1 ≤ 2*Nat.sqrt (4^j/6) by omega) 2
    nlinarith
  · by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    nlinarith

lemma unbounded_even_six_sqrt :
    ∀ B : ℕ, ∃ j : ℕ, B ≤ j ∧ Even (Nat.sqrt (4^j/6)) := by
  intro B
  classical
  let K : ℕ → ℕ := fun j => Nat.sqrt (4^j/6)
  have bounds (j : ℕ) : 6*(K j)^2 ≤ 4^j ∧
      4^j < 6*(K j+1)^2 := six_sqrt_bounds (4^j)
  by_contra none
  have odd_late (j : ℕ) (hj : B ≤ j) : Odd (K j) := by
    rcases Nat.even_or_odd (K j) with he | ho
    · exact (none ⟨j, hj, he⟩).elim
    · exact ho
  have double (j : ℕ) (hj : B ≤ j) : K (j+1)+1 = 2*(K j+1) := by
    obtain ⟨lower, upper⟩ := six_sqrt_double j
    change 2*K j ≤ K (j+1) at lower
    change K (j+1) < 2*K j+2 at upper
    obtain ⟨r, hr⟩ := odd_late (j+1) (by omega)
    omega
  have growth (t : ℕ) : K (B+t)+1 = 2^t*(K B+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show B+(t+1) = (B+t)+1 by omega, double (B+t) (by omega), ih]
      rw [pow_succ]
      ring
  let t := 12*(K B+1)
  let L := 2^t
  have hL : 12*(K B+1) < L := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hfour : 4^t = L^2 := by
    dsimp [L]
    calc
      4^t = ((2 : ℕ)^2)^t := by norm_num
      _ = (2^t)^2 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul]
  have hbottom := (bounds (B+t)).1
  rw [pow_add, hfour] at hbottom
  have hgrowth : K (B+t)+1 = L*(K B+1) := growth t
  have hsq := congrArg (fun z : ℕ => z^2) hgrowth
  have hdefect := Nat.mul_le_mul_right (L^2)
    (show 4^B+1 ≤ 6*(K B+1)^2 by have := (bounds B).2; omega)
  have hlarge := Nat.mul_le_mul_left L (show 12*(K B+1)+1 ≤ L by omega)
  nlinarith

lemma unbounded_even_odd_six_sqrt :
    ∀ B : ℕ, ∃ j : ℕ, B ≤ j ∧ Even (Nat.sqrt (4^j/6)) ∧
      Odd (Nat.sqrt (4^(j+1)/6)) := by
  intro B
  classical
  by_contra none
  obtain ⟨j, hj, heven⟩ := unbounded_even_six_sqrt B
  have stays_even (n : ℕ) (hn : j ≤ n) (he : Even (Nat.sqrt (4^n/6))) :
      Even (Nat.sqrt (4^(n+1)/6)) := by
    rcases Nat.even_or_odd (Nat.sqrt (4^(n+1)/6)) with he' | ho'
    · exact he'
    · exact (none ⟨n, by omega, he, ho'⟩).elim
  have all_even (t : ℕ) : Even (Nat.sqrt (4^(j+t)/6)) := by
    induction t with
    | zero => simpa using heven
    | succ t ih =>
      rw [show j+(t+1) = (j+t)+1 by omega]
      exact stays_even (j+t) (by omega) ih
  obtain ⟨n, k, hn, hodd, low, high⟩ := unbounded_odd_dyadic_scales j
  have hunique := six_sqrt_unique low high
  have he := all_even (n-j)
  rw [show j+(n-j) = n by omega, ← hunique] at he
  exact (Nat.not_even_iff_odd.mpr hodd) he

/-- Arithmetic rounding input for the improved exact consecutive-gap bound. -/
theorem unbounded_transition_dyadic_scales :
    ∀ B : ℕ, ∃ j K : ℕ, B ≤ j ∧ Even K ∧
      6*K^2+6*K+2 ≤ 4^j ∧ 4^j ≤ 6*K*(K+2) := by
  intro B
  obtain ⟨j, hj, heven, hodd⟩ := unbounded_even_odd_six_sqrt (max B 2)
  let K := Nat.sqrt (4^j/6)
  have hjB : B ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  change Even K at heven
  have hnext : Nat.sqrt (4^(j+1)/6) = 2*K+1 := by
    obtain ⟨hl, hh⟩ := six_sqrt_double j
    change 2*K ≤ Nat.sqrt (4^(j+1)/6) at hl
    change Nat.sqrt (4^(j+1)/6) < 2*K+2 at hh
    obtain ⟨r, hr⟩ := hodd
    omega
  obtain ⟨nextlow, _⟩ := six_sqrt_bounds (4^(j+1))
  rw [hnext, pow_succ 4 j] at nextlow
  have low : 6*K^2+6*K+2 ≤ 4^j := by nlinarith
  have high := (six_sqrt_bounds (4^j)).2
  change 4^j < 6*(K+1)^2 at high
  obtain ⟨u, hu⟩ := heven
  have xmod : 4^j % 8 = 0 := by
    rw [show j = (j-2)+2 by omega, pow_add]
    norm_num [Nat.mul_mod]
  have kmod : (6*(K+1)^2) % 8 = 6 := by
    rw [show 6*(K+1)^2 = 8*(3*u^2+3*u)+6 by rw [hu]; ring]
    omega
  have gap : 4^j+6 ≤ 6*(K+1)^2 := by omega
  refine ⟨j, K, hjB, ⟨u, hu⟩, low, ?_⟩
  nlinarith

#print axioms unbounded_transition_dyadic_scales

end WeirdResearchTransition
