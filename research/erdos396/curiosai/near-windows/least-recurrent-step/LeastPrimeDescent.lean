import RawSmoothStep

/-!
# Integer dilation of recurring smooth progressions

CurioSAI Lab, @parton69, Codex (gpt-6.2-astra). Division and growth preserve
positive upper density with the appropriate restriction on the start.
-/

namespace CarryLeastPrimeDescent

open Finset CarryRawSmoothStep
open scoped Classical

private theorem frequent_mono {A B : ℕ → Finset ℕ} (sub : ∀ X, A X ⊆ B X) :
    Frequent A → Frequent B := by
  rintro ⟨c, hc, many⟩
  refine ⟨c,hc,fun L => ?_⟩
  obtain ⟨X,hX,good⟩ := many L
  exact ⟨X,hX,good.trans_le (Nat.mul_le_mul_left c (card_le_card (sub X)))⟩

private theorem frequent_union {A B : ℕ → Finset ℕ} :
    Frequent (fun X => A X ∪ B X) → Frequent A ∨ Frequent B := by
  rintro ⟨c,hc,many⟩
  by_contra! neither
  have cap (S : ℕ → Finset ℕ) (hs : ¬ Frequent S) :
      ∃ L : ℕ, ∀ X ≥ L, (2*c)*(S X).card ≤ X := by
    by_contra! positive
    exact hs ⟨2*c,by omega,positive⟩
  obtain ⟨L,ha⟩ := cap A neither.1
  obtain ⟨M,hb⟩ := cap B neither.2
  obtain ⟨X,hX,hit⟩ := many (L+M)
  change X < c*(A X ∪ B X).card at hit
  have a := ha X (by omega)
  have b := hb X (by omega)
  have cover := Nat.mul_le_mul_left (2*c) (card_union_le (A X) (B X))
  rw [Nat.mul_add] at cover
  have dbl := Nat.mul_lt_mul_of_pos_left hit (by decide : 0<2)
  rw [← Nat.mul_assoc] at dbl
  omega

private theorem frequent_biUnion (s : Finset ℕ) (A : ℕ → ℕ → Finset ℕ) :
    Frequent (fun X => s.biUnion fun p => A p X) → ∃ p ∈ s, Frequent (A p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rintro ⟨b,_,pos⟩
    obtain ⟨X,_,good⟩ := pos 0
    simp at good
  | @insert a s ha ih =>
    intro pos
    have union : Frequent (fun X => A a X ∪ s.biUnion fun p => A p X) := by
      simpa only [Finset.biUnion_insert] using pos
    rcases frequent_union union with yes | recur
    · exact ⟨a,mem_insert_self a s,yes⟩
    · obtain ⟨p,hp,hf⟩ := ih recur
      exact ⟨p,mem_insert_of_mem hp,hf⟩

private theorem compress_prime (k C e p X : ℕ) (pe : 0 < p) :
    (((Ico (p * e * (C ^ 2 + 10)) X).filter fun a =>
      ∀ j ≤ k, ∀ q ∈ (a + p * e * j).primeFactors,
        p * e * q ^ 3 ≤ C * (a + p * e * j)).filter fun a => p ∣ a).card ≤
    ((Ico (e * (C ^ 2 + 10)) X).filter fun b =>
      ∀ j ≤ k, ∀ q ∈ (b + e * j).primeFactors,
        e * q ^ 3 ≤ C * (b + e * j)).card := by
  apply card_le_card_of_injOn fun a => a / p
  · intro a ha
    obtain ⟨ha, b, rfl⟩ := mem_filter.mp ha
    obtain ⟨interval, smooth⟩ := mem_filter.mp ha
    obtain ⟨low, high⟩ := mem_Ico.mp interval
    simp only [SetLike.mem_coe, Nat.mul_div_cancel_left _ pe, mem_filter, mem_Ico]
    have low' : e * (C ^ 2 + 10) ≤ b := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_assoc] using low) pe
    refine ⟨⟨low', lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pe) high⟩, ?_⟩
    intro j hj q hq
    have x0 := (Nat.mem_primeFactors.mp hq).2.2
    have qdiv := Nat.dvd_of_mem_primeFactors hq
    have repr : p * b + p * e * j = p * (b + e * j) := by ring
    have memb : q ∈ (p * b + p * e * j).primeFactors := by
      rw [repr]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_mul_of_dvd_right qdiv p, Nat.mul_ne_zero pe.ne' x0⟩
    have h := smooth j hj q memb
    rw [repr, Nat.mul_assoc, Nat.mul_left_comm C p] at h
    exact Nat.le_of_mul_le_mul_left h pe
  · intro a ha a' ha' h
    obtain ⟨b, rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨b', rfl⟩ := (mem_filter.mp ha').2
    simp only [Nat.mul_div_cancel_left _ pe] at h
    rw [h]


private theorem expand_normal (k e p X : ℕ) (hp : 0<p) :
    (normalizedStarts k p e X).card ≤
    ((normalizedStarts k p (p*e) (p*X)).filter fun a => p ∣ a).card := by
  apply card_le_card_of_injOn fun a => p*a
  · intro a ha
    obtain ⟨hin, smooth⟩ := mem_filter.mp ha
    obtain ⟨low,high⟩ := mem_Ico.mp hin
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,Nat.mul_lt_mul_of_pos_left high hp⟩, ?_⟩,
      dvd_mul_right p a⟩
    · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left p low
    · intro j hj q hq
      have repr : p*a+p*e*j = p*(a+e*j) := by ring
      rw [repr] at hq ⊢
      have qp := Nat.prime_of_mem_primeFactors hq
      have dv := Nat.dvd_of_mem_primeFactors hq
      have mh : e*q^3 ≤ p*(a+e*j) := by
        rcases qp.dvd_mul.mp dv with left | right
        · have small : q ≤ p := Nat.le_of_dvd hp left
          have ep : e*p^2 ≤ a := (Nat.mul_le_mul_left e (Nat.le_add_right ..)).trans low
          have ep' : e*p^2 ≤ a+e*j := ep.trans (Nat.le_add_right ..)
          calc e*q^3 ≤ e*p^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3)
               _ = p*(e*p^2) := by ring
               _ ≤ _ := Nat.mul_le_mul_left p ep'
        · have nz : a+e*j ≠ 0 := by
            intro zero
            have nzero := (Nat.mem_primeFactors.mp hq).2.2
            simp [zero] at nzero
          exact smooth j hj q (Nat.mem_primeFactors.mpr ⟨qp,right,nz⟩)
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left p mh
  · intro a ha b hb eq
    exact Nat.eq_of_mul_eq_mul_left hp eq

/-- Multiples in a progression of step p*e are frequent exactly when
the unscaled starts of step e are frequent. -/
theorem scalar_compression_iff (k e p : ℕ) (he : 0 < e) (hp : 0 < p) :
    Frequent (fun X => (rawStarts k (p*e) X).filter fun a => p ∣ a) ↔
      Frequent (rawStarts k e) := by
  have pe := Nat.mul_pos hp he
  have big := frequency_iff k p (p*e) hp pe (fun a => p ∣ a)
  have small : Frequent (rawStarts k e) ↔ Frequent (normalizedStarts k p e) := by
    simpa only [filter_true] using frequency_iff k p e hp he (fun _ => True)
  constructor
  · intro many
    obtain ⟨c,hc,rich⟩ := big.mp many
    apply small.mpr
    refine ⟨c,hc,fun L => ?_⟩
    obtain ⟨X,hX,hit⟩ := rich L
    exact ⟨X,hX,hit.trans_le (Nat.mul_le_mul_left c (compress_prime k p e p X hp))⟩
  · intro many
    obtain ⟨c,hc,rich⟩ := small.mp many
    apply big.mpr
    refine ⟨p*c,Nat.mul_pos hp hc,fun L => ?_⟩
    obtain ⟨X,hX,hit⟩ := rich L
    have up := Nat.mul_lt_mul_of_pos_left (hit.trans_le (Nat.mul_le_mul_left c (expand_normal k e p X hp))) hp
    exact ⟨p*X,hX.trans (Nat.le_mul_of_pos_left X hp),by simpa only [Nat.mul_assoc] using up⟩

/-- At the least recurring step above one, nonprimitive starts have upper density zero. -/
theorem least_step_primitive (k d : ℕ) (hd : 1 < d)
    (minimal : ∀ e : ℕ, 0 < e → e < d → ¬ Frequent (rawStarts k e)) :
    ¬ Frequent (fun X => (rawStarts k d X).filter fun a => ¬ a.Coprime d) := by
  intro many
  let A (p X : ℕ) := (rawStarts k d X).filter fun a => p ∣ a
  have pos : Frequent (fun X => d.primeFactors.biUnion fun p => A p X) := by
    apply frequent_mono _ many
    intro X a ha
    obtain ⟨hr,hn⟩ := mem_filter.mp ha
    obtain ⟨p,hp,pa,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pd,by omega⟩,
      mem_filter.mpr ⟨hr,pa⟩⟩
  obtain ⟨p,pp,rich⟩ := frequent_biUnion d.primeFactors A pos
  have hp := Nat.prime_of_mem_primeFactors pp
  obtain ⟨e,eq⟩ := Nat.dvd_of_mem_primeFactors pp
  have he : 0 < e := by
    by_contra! zero
    simp [show e=0 by omega] at eq
    omega
  have smaller : e < d := by
    rw [eq]
    have h2 := hp.two_le
    nlinarith
  apply minimal e he smaller
  apply (scalar_compression_iff k e p he hp.pos).mp
  simpa only [A,eq] using rich

end CarryLeastPrimeDescent
