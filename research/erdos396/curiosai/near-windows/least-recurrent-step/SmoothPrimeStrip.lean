import Mathlib

/-!
# Negligible fixed-ratio prime strips on cubic scales

CurioSAI Lab, @parton69, Codex (gpt-6.2-astra).

Among n ≤ K*t³, an integer with a divisor in the prime interval
[t,K*t] has zero relative density as t tends to infinity. This controls
the change of an onsite cube-smooth bound under any fixed dilation.
-/

namespace CarryPrimeStrip

open Finset Filter
open scoped Classical

theorem prime_counting_zero_density (b K : ℕ) (hK : 0 < K) :
    ∃ T : ℕ, ∀ t ≥ T, b * (K * t).primeCounting ≤ t := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) zero_lt_one)
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop ((b : ℝ) * K * (Real.log 4 + 1)))
  obtain ⟨T, hT⟩ := exists_nat_ge (max R (max S 2))
  refine ⟨T, fun t ht => ?_⟩
  have tb : (T : ℝ) ≤ t := by exact_mod_cast ht
  have tk : (t : ℝ) ≤ (K * t : ℕ) := by exact_mod_cast (Nat.le_mul_of_pos_left t hK)
  have xx : max R (max S 2) ≤ (K*t : ℕ) := (hT.trans tb).trans tk
  have lx := hR (K*t : ℕ) ((le_max_left ..).trans xx)
  have ly := hS (K*t : ℕ) (((le_max_left ..).trans (le_max_right ..)).trans xx)
  have lpos : 0 < Real.log (K*t : ℕ) := Real.log_pos (by
    have hh : (2 : ℝ) ≤ (K*t : ℕ) := ((le_max_right ..).trans (le_max_right ..)).trans xx
    linarith)
  rw [Nat.floor_natCast] at lx
  have bound := (le_div_iff₀ lpos).mp lx
  have first := mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ b by positivity)
  have second := mul_le_mul_of_nonneg_right ly (show (0:ℝ) ≤ t by positivity)
  have prod : ((b : ℝ) * (K*t).primeCounting) * Real.log (K*t : ℕ) ≤
      (t : ℝ) * Real.log (K*t : ℕ) := by
    push_cast at first
    calc _ ≤ (b:ℝ)*((Real.log 4 + 1)*((K:ℝ)*t)) := by simpa only [Nat.cast_mul, mul_assoc] using first
         _ = ((b:ℝ)*K*(Real.log 4+1))*t := by ring
         _ ≤ _ := by simpa only [mul_comm] using second
  exact_mod_cast le_of_mul_le_mul_right prod lpos

private theorem multiples_bound {t K q : ℕ} (ht : 0 < t) (qt : t ≤ q) :
    ((Icc 1 (K*t^3)).filter (fun n => q ∣ n)).card ≤ K*t^2 := by
  rw [show K*t^2 = (Icc 1 (K*t^2)).card by simp]
  apply card_le_card_of_injOn fun n => n/q
  · intro n hn
    obtain ⟨hm, w, rfl⟩ := mem_filter.mp hn
    have qp : 0 < q := ht.trans_le qt
    change q*w/q ∈ Icc 1 (K*t^2)
    rw [Nat.mul_div_cancel_left _ qp]
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    have wp : 0 < w := by
      by_contra! zero
      simp [show w=0 by omega] at lo
    refine mem_Icc.mpr ⟨wp, Nat.le_of_mul_le_mul_left ?_ ht⟩
    calc t*w ≤ q*w := Nat.mul_le_mul_right w qt
         _ ≤ K*t^3 := hi
         _ = t*(K*t^2) := by ring
  · intro n hn m hm eq
    obtain ⟨w,rfl⟩ := (mem_filter.mp hn).2
    obtain ⟨z,rfl⟩ := (mem_filter.mp hm).2
    change q*w/q = q*z/q at eq
    simp only [Nat.mul_div_cancel_left _ (ht.trans_le qt)] at eq
    rw [eq]

theorem cubic_strip (K b : ℕ) (hK : 0 < K) :
    ∃ T : ℕ, ∀ t ≥ T,
      b * ((Icc 1 (K*t^3)).filter fun n =>
        ∃ q ∈ Nat.primesLE (K*t), t ≤ q ∧ q ∣ n).card ≤ t^3 := by
  classical
  obtain ⟨U, cap⟩ := prime_counting_zero_density (b*K) K hK
  refine ⟨U+1, fun t ht => ?_⟩
  let J := (Nat.primesLE (K*t)).filter fun q => t ≤ q
  let mult (q : ℕ) := (Icc 1 (K*t^3)).filter fun n => q ∣ n
  have sub : ((Icc 1 (K*t^3)).filter fun n => ∃ q ∈ Nat.primesLE (K*t), t ≤ q ∧ q ∣ n)
      ⊆ J.biUnion mult := by
    intro n hn
    obtain ⟨hin, q, hq, tlo, dvd⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,tlo⟩,mem_filter.mpr ⟨hin,dvd⟩⟩
  have bound : (J.biUnion mult).card ≤ (K*t).primeCounting * (K*t^2) := by
    calc _ ≤ ∑ q ∈ J, (mult q).card := card_biUnion_le
         _ ≤ ∑ _q ∈ J, K*t^2 := sum_le_sum fun q hq =>
             multiples_bound (by omega) (mem_filter.mp hq).2
         _ = J.card*(K*t^2) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_card (filter_subset (fun q => t ≤ q) (Nat.primesLE (K*t))))
  have big := Nat.mul_le_mul_left b ((card_le_card sub).trans bound)
  exact big.trans (calc b*((K*t).primeCounting*(K*t^2)) = (b*K*(K*t).primeCounting)*t^2 := by ring
                        _ ≤ t*t^2 := Nat.mul_le_mul_right _ (cap t (by omega))
                        _ = t^3 := by ring)



/-- On every sufficiently large ordinary dyad, a fixed multiplicative band
around the cube of a prime divisor is negligible at all of finitely many offsets. -/
theorem translated_cube_boundary (k d M H b : ℕ) (hM : 0 < M) :
    ∃ Y : ℕ, ∀ X ≥ Y, b * ((Ico X (H*X)).filter fun a =>
      ∃ j ≤ k, ∃ q ∈ (a+d*j).primeFactors,
        a+d*j ≤ M*q^3 ∧ q^3 ≤ M*(a+d*j)).card ≤ X := by
  classical
  let K := (8*(H+1))*M^2
  have kp : 0 < K := by dsimp [K]; positivity
  obtain ⟨V,cap⟩ := cubic_strip K (b*(k+1)) kp
  refine ⟨M*(V+1)^3 + d*k, fun X hX => ?_⟩
  let t := Nat.nthRoot 3 (X/M)
  have initial : (V+1)^3 ≤ X/M :=
    (Nat.le_div_iff_mul_le hM).mpr (by rw [Nat.mul_comm]; omega)
  have vt : V+1 ≤ t := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr initial
  have tp : 0 < t := by omega
  have t3 : t^3 ≤ X/M := Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0))
  have tX : t^3 ≤ X := t3.trans (Nat.div_le_self ..)
  have next : X/M < (t+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have upper : X ≤ 8*M*t^3 := by
    calc X ≤ M*(X/M+1) := (Nat.lt_mul_div_succ X hM).le
         _ ≤ M*(t+1)^3 := Nat.mul_le_mul_left M next
         _ ≤ M*(2*t)^3 := Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) 3)
         _ = _ := by ring
  let S := (Icc 1 (K*t^3)).filter fun n =>
    ∃ q ∈ Nat.primesLE (K*t), t ≤ q ∧ q ∣ n
  let B (j : ℕ) := (Ico X (H*X)).filter fun a =>
    ∃ q ∈ (a+d*j).primeFactors, a+d*j ≤ M*q^3 ∧ q^3 ≤ M*(a+d*j)
  have each (j : ℕ) (hj : j ∈ range (k+1)) : (B j).card ≤ S.card := by
    apply card_le_card_of_injOn fun a => a+d*j
    · intro a ha
      obtain ⟨interval,q,hq,w1,w2⟩ := mem_filter.mp ha
      obtain ⟨low,high⟩ := mem_Ico.mp interval
      have js : d*j ≤ d*k := Nat.mul_le_mul_left d (by simpa using mem_range.mp hj)
      have ps := Nat.prime_of_mem_primeFactors hq
      have md := Nat.dvd_of_mem_primeFactors hq
      have mz : 0 < a+d*j := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2
      have mX : a+d*j ≤ (H+1)*X := by rw [Nat.add_mul, one_mul]; omega
      have M2 : M ≤ M^2 := Nat.le_self_pow (by decide) _
      have mT : a+d*j ≤ K*t^3 := by
        calc a+d*j ≤ (H+1)*(8*M*t^3) := mX.trans (Nat.mul_le_mul_left (H+1) upper)
             _ = (8*(H+1))*M*t^3 := by ring
             _ ≤ K*t^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (8*(H+1)) M2)
      have qt : t ≤ q := by
        apply (Nat.pow_left_strictMono (by decide : 3 ≠ 0)).le_iff_le.mp
        have raw : X/M ≤ (M*q^3)/M := Nat.div_le_div_right (low.trans ((Nat.le_add_right ..).trans w1))
        exact t3.trans (by simpa only [Nat.mul_div_cancel_left _ hM] using raw)
      have qk : q ≤ K*t := by
        apply (Nat.pow_left_strictMono (by decide : 3 ≠ 0)).le_iff_le.mp
        calc q^3 ≤ M*((H+1)*(8*M*t^3)) := w2.trans (Nat.mul_le_mul_left M (mX.trans (Nat.mul_le_mul_left (H+1) upper)))
             _ = K*t^3 := by dsimp [K]; ring
             _ ≤ K^3*t^3 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
             _ = (K*t)^3 := by ring
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mz,mT⟩,
        q,Nat.mem_primesLE.mpr ⟨qk,ps⟩,qt,md⟩
    · intro a ha a' ha' eq
      exact Nat.add_right_cancel eq
  have sub : ((Ico X (H*X)).filter fun a => ∃ j ≤ k, ∃ q ∈ (a+d*j).primeFactors,
        a+d*j ≤ M*q^3 ∧ q^3 ≤ M*(a+d*j)) ⊆ (range (k+1)).biUnion B := by
    intro a ha
    obtain ⟨interval,j,hj,q,hq,w1,w2⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨interval,q,hq,w1,w2⟩⟩
  have bound : ((range (k+1)).biUnion B).card ≤ (k+1)*S.card := by
    calc _ ≤ ∑ j ∈ range (k+1), (B j).card := card_biUnion_le
         _ ≤ ∑ _j ∈ range (k+1), S.card := sum_le_sum each
         _ = _ := by simp
  have low := Nat.mul_le_mul_left b ((card_le_card sub).trans bound)
  have hcap := cap t (by omega)
  change b*(k+1)*S.card ≤ t^3 at hcap
  rw [Nat.mul_assoc] at hcap
  exact low.trans (hcap.trans tX)


/-- The same exceptional sets have ordinary density zero on prefixes. -/
theorem prefix_cube_boundary (k d M b : ℕ) (hM : 0 < M) :
    ∃ Y : ℕ, ∀ X ≥ Y, b * ((range X).filter fun a =>
      ∃ j ≤ k, ∃ q ∈ (a+d*j).primeFactors,
        a+d*j ≤ M*q^3 ∧ q^3 ≤ M*(a+d*j)).card ≤ X := by
  classical
  by_cases b0 : b = 0
  · subst b
    exact ⟨0,by simp⟩
  have bp : 0 < b := Nat.pos_of_ne_zero b0
  let H := 4*b+1
  obtain ⟨V, cap⟩ := translated_cube_boundary k d M H b hM
  refine ⟨(2*b)*(V+1), fun X large => ?_⟩
  let t := X/(2*b)
  have tb : 0 < 2*b := by omega
  have high : V+1 ≤ t := (Nat.le_div_iff_mul_le tb).mpr (by simpa only [Nat.mul_comm] using large)
  have tlo : (2*b)*t ≤ X := Nat.mul_div_le X (2*b)
  have one : t ≤ b*t := Nat.le_mul_of_pos_left t bp
  have above : X ≤ H*t := by
    calc X ≤ (2*b)*(t+1) := (Nat.lt_mul_div_succ X tb).le
         _ ≤ (2*b)*(2*t) := Nat.mul_le_mul_left (2*b) (by omega)
         _ ≤ H*t := by dsimp [H]; nlinarith
  let bad (a : ℕ) := ∃ j ≤ k, ∃ q ∈ (a+d*j).primeFactors,
        a+d*j ≤ M*q^3 ∧ q^3 ≤ M*(a+d*j)
  let tail := (Ico t (H*t)).filter bad
  have sub : (range X).filter bad ⊆ (range t) ∪ tail := by
    intro a ha
    obtain ⟨ar, yes⟩ := mem_filter.mp ha
    have ax := mem_range.mp ar
    by_cases small : a < t
    · exact mem_union_left _ (mem_range.mpr small)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,yes⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at size
  have info := Nat.mul_le_mul_left b size
  rw [Nat.mul_add] at info
  have step : b*tail.card ≤ t := cap t (by omega)
  change b*((range X).filter bad).card ≤ X
  change 2 * b * t ≤ X at tlo
  rw [Nat.mul_assoc] at tlo
  omega

/-- Changing a fixed multiplicative coefficient in the onsite cubic cutoff
changes the progressions on a set of ordinary density zero. -/
theorem normalized_change (k C d b : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∃ Y : ℕ, ∀ X ≥ Y, b * ((range X).filter fun a => ¬
      ((∀ j ≤ k, ∀ q ∈ (a+d*j).primeFactors, q^3 ≤ a+d*j) ↔
       (∀ j ≤ k, ∀ q ∈ (a+d*j).primeFactors, d*q^3 ≤ C*(a+d*j)))).card ≤ X := by
  let M := max d C
  have hm : 0 < M := hd.trans_le (le_max_left ..)
  obtain ⟨Y,hY⟩ := prefix_cube_boundary k d M b hm
  refine ⟨Y, fun X hX => (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (hY X hX)⟩
  intro a ha
  obtain ⟨ar,change⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ar, ?_⟩
  by_contra! no
  apply change
  constructor
  · intro raw j hj q hq
    by_contra! fail
    have small := raw j hj q hq
    have right : a+d*j ≤ M*q^3 := by
      exact ((Nat.le_mul_of_pos_left _ hC).trans fail.le).trans
        (Nat.mul_le_mul_right _ (le_max_left d C))
    exact (not_le_of_gt (no j hj q hq right)) (small.trans (Nat.le_mul_of_pos_left _ hm))
  · intro normalized j hj q hq
    by_contra! fail
    have inside := normalized j hj q hq
    have first := fail.le.trans (Nat.le_mul_of_pos_left (q^3) hm)
    have second := ((Nat.le_mul_of_pos_left (q^3) hd).trans inside).trans
      (Nat.mul_le_mul_right _ (le_max_right d C))
    exact (not_le_of_gt (no j hj q hq first)) second

end CarryPrimeStrip
