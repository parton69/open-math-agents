import MelfiBase

/-!
# Refined Melfi construction and a weaker prime-gap assumption

The divisor decomposition and basic arithmetic helpers are from @biondadave's
accepted Left to Solve formalization, copied with attribution in `MelfiBase`.
The endpoint condition and prime-gap optimization here refine that argument.

Source: G. Melfi, *On the conditional infiniteness of primitive weird numbers*,
J. Number Theory 147 (2015), 508–514, doi:10.1016/j.jnt.2014.07.024.
-/

namespace WeirdResearch

open Finset OMAMelfiGap

-- The abundance lies strictly between two consecutive blocks of divisor sums.
lemma endpoint_gap (M p q b c A0 B C : ℕ) (hpa : p + (b + 4 + 2 * c) = 2 * M) (hqb : q = 2 * M + b)
    (hA0 : A0 + 1 ≤ M) (hsize : (b + 4 + 2 * c) * ((b + 4 + 2 * c) + b) < 2 * M + 2 * b + 2)
    (heq : A0 + p * B + q * C = M * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1)) : False := by
  have hpq : p ≤ q := by omega
  rcases Nat.lt_or_ge c (B + C) with h | h
  swap
  · have h1 : p * B ≤ q * B := Nat.mul_le_mul_right B hpq
    have h2 : q * (B + C) ≤ q * c := Nat.mul_le_mul_left q h
    subst hqb
    nlinarith
  · have h1 : p * C ≤ q * C := Nat.mul_le_mul_right C hpq
    have h2 : p * (c + 1) ≤ p * (B + C) := Nat.mul_le_mul_left p h
    have e : p * (c + 1) + (b + 4 + 2 * c) * (c + 1) = 2 * M * (c + 1) := by
      rw [← hpa]; ring
    nlinarith

-- Refined endpoint form of Melfi's construction in the variables M = 2^(k+1).
theorem endpoint_core (k M p q b c : ℕ) (hM : M = 2 ^ (k + 1)) (hpa : p + (b + 4 + 2 * c) = 2 * M)
    (hqb : q = 2 * M + b) (hsize : (b + 4 + 2 * c) * ((b + 4 + 2 * c) + b) < 2 * M + 2 * b + 2)
    (hp : p.Prime) (hq : q.Prime) : Erdos470.PrimitiveWeird (2 ^ k * p * q) := by
  -- basic size facts
  have hM2 : 2 ≤ M := by rw [hM]; exact Nat.le_self_pow (by omega) 2
  have ha : b + 4 + 2 * c < M := by
    rcases Nat.lt_or_ge (b + 4 + 2 * c) M with h | h
    · exact h
    · have hmul : 4 * b ≤ (b + 4 + 2 * c) * b :=
        Nat.mul_le_mul_right b (by omega)
      have hsquare : 4 * (b + 4 + 2 * c) ≤ (b + 4 + 2 * c) * (b + 4 + 2 * c) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hM
      subst hM
      nlinarith
    · exact h0
  have hpM : M < p := by omega
  have hqM : 2 * M ≤ q := by omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpq : p ≠ q := by omega
  have hn0 : 2 ^ k * p * q ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero
  have hσ := sum_divisors_two_pow_mul_mul k p q hp hq hp2 hq2 hpq
  rw [← hM] at hσ
  have h2n : 2 * (2 ^ k * p * q) = M * (p * q) := by rw [hM]; ring
  -- the key identity: (p + 1)(q + 1) + abundance = M (p + q + 1)
  have key : (p + 1) * (q + 1) + (M * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1)) =
      M * (p + q + 1) := by
    have hp' : (p : ℤ) = 2 * M - b - 4 - 2 * c := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hpa
      push_cast at this
      linarith
    have hq' : (q : ℤ) = 2 * M + b := by exact_mod_cast hqb
    have : ((p : ℤ) + 1) * ((q : ℤ) + 1) + ((M : ℤ) * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1)) =
        (M : ℤ) * (p + q + 1) := by
      rw [hp', hq']; ring
    exact_mod_cast this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- abundant
    rw [Nat.abundant_iff_sum_divisors, h2n]
    nlinarith
  · -- not pseudoperfect
    rintro ⟨-, s, hs, hsum⟩
    have hsd := Finset.sum_sdiff hs (f := fun x => x)
    have hpd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ k * p * q)
    set T := ∑ x ∈ (2 ^ k * p * q).properDivisors \ s, x with hT
    -- T + 2n = sigma(n), so T is the abundance
    have hTeq : T = M * (2 * c + 1) + (b + 3 + 2 * c) * (b + 1) := by
      nlinarith
    have hsmall : T < p * q := by
      rw [hTeq]
      nlinarith
    have htsub : (2 ^ k * p * q).properDivisors \ s ⊆ (2 ^ k * p * q).divisors :=
      (Finset.sdiff_subset).trans (Nat.properDivisors_subset_divisors)
    obtain ⟨A0, B, C, hABC, hA0⟩ := decomp k p q hp hq hpq _ htsub hsmall
    rw [← hM] at hA0
    exact endpoint_gap M p q b c A0 B C hpa hqb hA0 hsize (by rw [← hABC, ← hT, hTeq])
  · -- primitive: every proper divisor is non-abundant
    intro d hd hw
    have hab := hw.1
    rcases dvd_cases k p q d hk hp hq hd with h | h | h
    · have hk' : k - 1 + 2 = k + 1 := by omega
      have hnot := not_abundant_two_pow_mul_mul (k - 1) p q hp hq hp2 hq2 hpq
        (by rw [hk', ← hM]; omega) (by rw [hk', ← hM]; omega)
      exact hnot (Nat.Abundant.of_dvd hab h
        (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero))
    · have hnot := not_abundant_two_pow_mul_prime k q hq hq2 (by rw [← hM]; omega)
      exact hnot (Nat.Abundant.of_dvd hab h (Nat.mul_ne_zero (by positivity) hq.ne_zero))
    · have hnot := not_abundant_two_pow_mul_prime k p hp hp2 (by rw [← hM]; omega)
      exact hnot (Nat.Abundant.of_dvd hab h (Nat.mul_ne_zero (by positivity) hp.ne_zero))

/-- Endpoint refinement of the sufficient Melfi construction. The strict
inequality is equivalent to placing the abundance below the next divisor-sum
block. It extends the previously formalized bound `a * (a + b) < 2^(k+2)`. -/
theorem melfi_endpoint : ∀ k a b : ℕ, b + 3 < a → a * (a + b) < 2 ^ (k + 2) + 2 * b + 2 → (2 ^ (k + 2) - a).Prime →
    (2 ^ (k + 2) + b).Prime →
    Erdos470.PrimitiveWeird (2 ^ k * (2 ^ (k + 2) - a) * (2 ^ (k + 2) + b)) := by
  intro k a b hab hsize hp hq
  set M := 2 ^ (k + 1) with hM
  have hX : 2 ^ (k + 2) = 2 * M := by rw [hM]; ring
  rw [hX] at hsize hp hq ⊢
  have hM2 : 2 ≤ M := by rw [hM]; exact Nat.le_self_pow (by omega) 2
  have haM : a < M := by
    rcases Nat.lt_or_ge a M with h | h
    · exact h
    · have hmul : 4 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
      have hsquare : 4 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
      nlinarith
  set p := 2 * M - a with hpdef
  set q := 2 * M + b with hqdef
  have hpa : p + a = 2 * M := by omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq2
  obtain ⟨c, hc⟩ : ∃ c, a = b + 4 + 2 * c := ⟨(a - b - 4) / 2, by omega⟩
  subst hc
  exact endpoint_core k M p q b c hM hpa hqdef hsize hp hq


/-- A concrete instance covered by the endpoint refinement but not by the
previous sufficient inequality `a*(a+b)<X`: here `8280 ≥ 8192`. -/
theorem endpoint_example : Erdos470.PrimitiveWeird 137129756672 := by
  have h := melfi_endpoint 11 69 51 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  convert h using 1
  norm_num


-- Every sufficiently large Y has a prime r > Y with 25 (r - Y)^2 < 4Y.
lemma next_prime_close_two_fifths
    (h : ∀ᶠ n in Filter.atTop, (primeGap n : ℝ) < √ ((Nat.nth Nat.Prime n : ℕ) : ℝ) * 2 / 5) :
    ∃ N1 : ℕ, ∀ Y : ℕ, N1 ≤ Y → ∃ r, r.Prime ∧ Y < r ∧ 25 * (r - Y) ^ 2 < 4 * Y := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨Nat.nth Nat.Prime N0 + 2, fun Y hY => ?_⟩
  have hex : ∃ n, Y < Nat.nth Nat.Prime (n + 1) :=
    ⟨Y, lt_of_lt_of_le (Nat.lt_succ_self Y) (hmono.id_le (Y + 1))⟩
  classical
  set n0 := Nat.find hex with hn0def
  have hn0 : Y < Nat.nth Nat.Prime (n0 + 1) := Nat.find_spec hex
  have hlow : Nat.nth Nat.Prime n0 ≤ Y := by
    rcases Nat.eq_zero_or_pos n0 with h0 | h0
    · rw [h0, Nat.nth_prime_zero_eq_two]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, n0 = m + 1 := ⟨n0 - 1, by omega⟩
      have hmin := Nat.find_min hex (show m < n0 by omega)
      rw [hm]
      exact not_lt.mp hmin
  have hN0n0 : N0 ≤ n0 := by
    have : Nat.nth Nat.Prime N0 < Nat.nth Nat.Prime (n0 + 1) := by omega
    have := hmono.lt_iff_lt.mp this
    omega
  have hgap := hN0 n0 hN0n0
  refine ⟨Nat.nth Nat.Prime (n0 + 1), Nat.prime_nth_prime _, hn0, ?_⟩
  have hle : Nat.nth Nat.Prime (n0 + 1) - Y ≤ primeGap n0 := by
    unfold primeGap
    omega
  have h1 : ((Nat.nth Nat.Prime (n0 + 1) - Y : ℕ) : ℝ) < √ (Y : ℝ) * 2 / 5 := by
    have hc : ((Nat.nth Nat.Prime (n0 + 1) - Y : ℕ) : ℝ) ≤ (primeGap n0 : ℝ) := by
      exact_mod_cast hle
    have hs : √ ((Nat.nth Nat.Prime n0 : ℕ) : ℝ) ≤ √ (Y : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hlow)
    linarith
  have h0 : (0 : ℝ) ≤ ((Nat.nth Nat.Prime (n0 + 1) - Y : ℕ) : ℝ) := by positivity
  have h2 : (5 * ((Nat.nth Nat.Prime (n0 + 1) - Y : ℕ) : ℝ)) ^ 2 < (2 * √ (Y : ℝ)) ^ 2 := by
    have : 5 * ((Nat.nth Nat.Prime (n0 + 1) - Y : ℕ) : ℝ) < 2 * √ (Y : ℝ) := by linarith
    exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
  have hsqrt : (√ (Y : ℝ)) ^ 2 = (Y : ℝ) := Real.sq_sqrt (by positivity)
  have h3 : ((25 * (Nat.nth Nat.Prime (n0 + 1) - Y) ^ 2 : ℕ) : ℝ) < (4 * Y : ℕ) := by
    push_cast
    nlinarith
  exact_mod_cast h3

/-- A prime gap bound with coefficient `2/5` suffices for infinitely many
primitive weird numbers. This weakens the coefficient `1/10` in Melfi's
published conditional consequence without changing the square-root exponent. -/
theorem gap_two_fifths_imp_infinite
    (h : ∀ᶠ n in Filter.atTop,
      (primeGap n : ℝ) < √ ((Nat.nth Nat.Prime n : ℕ) : ℝ) * 2 / 5) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  obtain ⟨N1, hN1⟩ := next_prime_close_two_fifths h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  set j := B + N1 + 4 with hj
  set L := 2 ^ j with hL
  have hjL : j < L := Nat.lt_two_pow_self
  have hL16 : 16 ≤ L := by
    rw [hL]
    calc 16 = 2 ^ 4 := by norm_num
         _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : 2 ^ (2 * j + 8) = 256 * L ^ 2 := by rw [hL]; ring
  have hLL : L ≤ L ^ 2 := by nlinarith
  obtain ⟨q, hq, hXq, hqb⟩ := hN1 (256 * L ^ 2) (by nlinarith)
  obtain ⟨r, hr, hYr, hrt⟩ := hN1 (256 * L ^ 2 - 13 * L) (by omega)
  set b := q - 256 * L ^ 2 with hb
  set t := r - (256 * L ^ 2 - 13 * L) with ht
  have h5b : 5 * b < 32 * L := by
    rcases Nat.lt_or_ge (5 * b) (32 * L) with h' | h'
    · exact h'
    · nlinarith
  have h5t : 5 * t < 32 * L := by
    rcases Nat.lt_or_ge (5 * t) (32 * L) with h' | h'
    · exact h'
    · have : 256 * L ^ 2 - 13 * L ≤ 256 * L ^ 2 := Nat.sub_le _ _
      nlinarith
  set a := 13 * L - t with ha
  have hab : b + 3 < a := by omega
  have hsize : a * (a + b) < 2 ^ (2 * j + 6 + 2) := by
    rw [show 2 * j + 6 + 2 = 2 * j + 8 by omega, hX]
    have h1 : a ≤ 13 * L := by omega
    have h2 : 5 * (a + b) < 97 * L := by omega
    have h3 : a * (5 * (a + b)) ≤ (13 * L) * (5 * (a + b)) :=
      Nat.mul_le_mul_right _ h1
    have h4 : (13 * L) * (5 * (a + b)) < (13 * L) * (97 * L) :=
      Nat.mul_lt_mul_of_pos_left h2 (by omega)
    nlinarith
  have hpr : 2 ^ (2 * j + 6 + 2) - a = r := by
    rw [show 2 * j + 6 + 2 = 2 * j + 8 by omega, hX]
    omega
  have hqr : 2 ^ (2 * j + 6 + 2) + b = q := by
    rw [show 2 * j + 6 + 2 = 2 * j + 8 by omega, hX]
    omega
  have hpw := OMAMelfiGap.melfi (2 * j + 6) a b hab hsize
    (by rw [hpr]; exact hr) (by rw [hqr]; exact hq)
  have hle := hB hpw
  rw [hpr, hqr] at hle
  have hbig : 2 ^ (2 * j + 6) ≤ 2 ^ (2 * j + 6) * r * q := by
    have h1 : 1 ≤ r := hr.one_lt.le
    have h2 : 1 ≤ q := hq.one_lt.le
    calc 2 ^ (2 * j + 6) = 2 ^ (2 * j + 6) * 1 * 1 := by ring
         _ ≤ 2 ^ (2 * j + 6) * r * q := by gcongr
  have hjj : 2 * j + 6 < 2 ^ (2 * j + 6) := Nat.lt_two_pow_self
  omega

end WeirdResearch

namespace WeirdResearch

/-- A maximum prime-gap estimate gives a prime in every sufficiently large
right-sided interval of the corresponding length. -/
lemma next_prime_close_real (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n in Filter.atTop,
      (primeGap n : ℝ) < c * √ ((Nat.nth Nat.Prime n : ℕ) : ℝ)) :
    ∃ N1 : ℕ, ∀ Y : ℕ, N1 ≤ Y →
      ∃ r, r.Prime ∧ Y < r ∧ ((r - Y : ℕ) : ℝ) < c * √ (Y : ℝ) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨Nat.nth Nat.Prime N0 + 2, fun Y hY => ?_⟩
  have hex : ∃ n, Y < Nat.nth Nat.Prime (n + 1) :=
    ⟨Y, lt_of_lt_of_le (Nat.lt_succ_self Y) (hmono.id_le (Y + 1))⟩
  classical
  set n0 := Nat.find hex with hn0def
  have hn0 : Y < Nat.nth Nat.Prime (n0 + 1) := Nat.find_spec hex
  have hlow : Nat.nth Nat.Prime n0 ≤ Y := by
    rcases Nat.eq_zero_or_pos n0 with h0 | h0
    · rw [h0, Nat.nth_prime_zero_eq_two]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, n0 = m + 1 := ⟨n0 - 1, by omega⟩
      have hmin := Nat.find_min hex (show m < n0 by omega)
      rw [hm]
      exact not_lt.mp hmin
  have hN0n0 : N0 ≤ n0 := by
    have : Nat.nth Nat.Prime N0 < Nat.nth Nat.Prime (n0 + 1) := by omega
    have := hmono.lt_iff_lt.mp this
    omega
  have hgap := hN0 n0 hN0n0
  refine ⟨Nat.nth Nat.Prime (n0 + 1), Nat.prime_nth_prime _, hn0, ?_⟩
  have hle : Nat.nth Nat.Prime (n0 + 1) - Y ≤ primeGap n0 := by
    unfold primeGap
    omega
  have hc' : ((Nat.nth Nat.Prime (n0 + 1) - Y : ℕ) : ℝ) ≤ (primeGap n0 : ℝ) := by
    exact_mod_cast hle
  have hs : √ ((Nat.nth Nat.Prime n0 : ℕ) : ℝ) ≤ √ (Y : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hlow)
  exact lt_of_le_of_lt hc' (lt_of_lt_of_le hgap (mul_le_mul_of_nonneg_left hs hc.le))

set_option maxHeartbeats 1000000 in
/-- Two prime intervals suffice whenever their normalized widths and separation
satisfy `2*c < d` and `d*(d+c) < 1`. -/
theorem gap_parameter_imp_infinite (c d : ℝ) (hc : 0 < c)
    (hcd : 2 * c < d) (hd : d * (d + c) < 1)
    (h : ∀ᶠ n in Filter.atTop,
      (primeGap n : ℝ) < c * √ ((Nat.nth Nat.Prime n : ℕ) : ℝ)) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by
    by_contra hnot
    have hge : 1 ≤ d := le_of_not_gt hnot
    nlinarith [mul_pos hd0 hc]
  have hsep0 : 0 < d - 2 * c := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / (d - 2 * c))
  have hK' : 3 < (d - 2 * c) * K := by
    have := (div_lt_iff₀ hsep0).mp hK
    nlinarith
  obtain ⟨N1, hN1⟩ := next_prime_close_real c hc h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  set j := B + N1 + K + 4 with hj
  set L := 2 ^ j with hL
  have hjL : j < L := Nat.lt_two_pow_self
  have hL4 : 4 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hKL : (K : ℝ) < L := by exact_mod_cast (show K < L by omega)
  have hsep : 6 < 2 * (d - 2 * c) * L := by
    have := mul_lt_mul_of_pos_left hKL hsep0
    nlinarith
  have hX : 2 ^ (2 * j + 2) = 4 * L ^ 2 := by rw [hL]; ring
  have hLL : L ≤ L ^ 2 := by nlinarith
  set D : ℕ := ⌊2 * d * L⌋₊ with hD
  have hDle : (D : ℝ) ≤ 2 * d * L := Nat.floor_le (by positivity)
  have hDgt : 2 * d * L < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hDsmall : D ≤ 2 * L := by
    have hdL := mul_lt_mul_of_pos_right hd1 hL0
    have : (D : ℝ) < 2 * L := by nlinarith
    exact_mod_cast this.le
  have hDX : D ≤ 4 * L ^ 2 := by omega
  obtain ⟨q, hq, hXq, hqb⟩ := hN1 (4 * L ^ 2) (by omega)
  obtain ⟨r, hr, hYr, hrt⟩ := hN1 (4 * L ^ 2 - D) (by omega)
  set b := q - 4 * L ^ 2 with hb
  set t := r - (4 * L ^ 2 - D) with ht
  have hsqrtX : √ ((4 * L ^ 2 : ℕ) : ℝ) = 2 * L := by
    have hs := Real.sqrt_sq_eq_abs (2 * (L : ℝ))
    have heq : ((4 * L ^ 2 : ℕ) : ℝ) = (2 * (L : ℝ)) ^ 2 := by push_cast; ring
    rw [heq, hs, abs_of_nonneg (by positivity)]
  have hsqrtY : √ ((4 * L ^ 2 - D : ℕ) : ℝ) ≤ 2 * L := by
    rw [← hsqrtX]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (4 * L ^ 2) D)
  have hbclose : (b : ℝ) < 2 * c * L := by
    rw [hsqrtX] at hqb
    dsimp [b]
    nlinarith
  have htclose : (t : ℝ) < 2 * c * L := by
    have := mul_le_mul_of_nonneg_left hsqrtY hc.le
    dsimp [t]
    nlinarith
  have htD : t ≤ D := by
    have : (t : ℝ) < D := by nlinarith
    exact_mod_cast this.le
  set a := D - t with ha
  have haeq : (a : ℝ) + t = D := by exact_mod_cast Nat.sub_add_cancel htD
  have hale : (a : ℝ) ≤ 2 * d * L := by nlinarith
  have hab : b + 3 < a := by
    have : (b : ℝ) + 3 < a := by nlinarith
    exact_mod_cast this
  have hsize : a * (a + b) < 2 ^ (2 * j + 2) := by
    rw [hX]
    have hsum : (a : ℝ) + b < 2 * (d + c) * L := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hale (show 0 ≤ (a : ℝ) + b by positivity)
    have hmul' := mul_lt_mul_of_pos_left hsum (show 0 < 2 * d * L by positivity)
    have hlarge := mul_lt_mul_of_pos_right hd (show 0 < 4 * (L : ℝ) ^ 2 by positivity)
    have hfinal : (a : ℝ) * (a + b) < 4 * (L : ℝ) ^ 2 := by nlinarith
    exact_mod_cast hfinal
  have hpr : 2 ^ (2 * j + 2) - a = r := by rw [hX]; omega
  have hqr : 2 ^ (2 * j + 2) + b = q := by rw [hX]; omega
  have hpw := OMAMelfiGap.melfi (2 * j) a b hab hsize
    (by rw [hpr]; exact hr) (by rw [hqr]; exact hq)
  have hle := hB hpw
  rw [hpr, hqr] at hle
  have hbig : 2 ^ (2 * j) ≤ 2 ^ (2 * j) * r * q := by
    have h1 : 1 ≤ r := hr.one_lt.le
    have h2 : 1 ≤ q := hq.one_lt.le
    calc 2 ^ (2 * j) = 2 ^ (2 * j) * 1 * 1 := by ring
         _ ≤ 2 ^ (2 * j) * r * q := by gcongr
  have hjj : 2 * j < 2 ^ (2 * j) := Nat.lt_two_pow_self
  omega

/-- Every positive prime-gap coefficient below `1 / sqrt 6` suffices for
infinitely many primitive weird numbers. The square-root exponent and the
prime-gap hypothesis remain conditional. -/
theorem gap_six_square_imp_infinite (c : ℝ) (hc : 0 < c) (hc6 : 6 * c ^ 2 < 1)
    (h : ∀ᶠ n in Filter.atTop,
      (primeGap n : ℝ) < c * √ ((Nat.nth Nat.Prime n : ℕ) : ℝ)) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  set e := (1 - 6 * c ^ 2) / (5 * c + 2) with he
  have hden : 0 < 5 * c + 2 := by positivity
  have he0 : 0 < e := div_pos (by linarith) hden
  have heeq : e * (5 * c + 2) = 1 - 6 * c ^ 2 := by
    dsimp [e]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have he1 : e < 1 := by
    dsimp [e]
    rw [div_lt_one hden]
    nlinarith [sq_nonneg c]
  have he2 : e ^ 2 < 2 * e := by nlinarith [mul_pos he0 (sub_pos.mpr he1)]
  apply gap_parameter_imp_infinite c (2 * c + e) hc (by linarith) _ h
  nlinarith

end WeirdResearch
