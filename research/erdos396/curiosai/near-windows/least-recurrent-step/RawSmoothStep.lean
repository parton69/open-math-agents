import SmoothPrimeStrip
import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4_H1_R1

/-!
# Removing the normalizing coefficient from the recurring-step hypothesis

CurioSAI Lab, @parton69, Codex (gpt-6.2-astra).
The raw hypothesis tests ordinary cube-smooth progressions from the first
positive integer, with any prime of the fixed recurring step. Chebyshev's
prime counting estimate removes the fixed scale coefficient and the lower
cutoff, also on starts restricted to any prescribed set.
-/

namespace CarryRawSmoothStep

open Finset
open scoped Classical

def Frequent (A : ℕ → Finset ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ L : ℕ, ∃ X ≥ L, X < c * (A X).card

def rawStarts (k d X : ℕ) : Finset ℕ :=
  (range X).filter fun a => ∀ j ≤ k, ∀ q ∈ (a+d*j).primeFactors, q^3 ≤ a+d*j

def normalizedStarts (k C d X : ℕ) : Finset ℕ :=
  (Ico (d*(C^2+10)) X).filter fun a =>
    ∀ j ≤ k, ∀ q ∈ (a+d*j).primeFactors, d*q^3 ≤ C*(a+d*j)

def CommonPrime : Prop :=
  ∀ k d : ℕ, 1 < d → Frequent (rawStarts k d) →
    ∃ p ∈ d.primeFactors, Frequent (fun X => (rawStarts k d X).filter fun a => p ∣ a)

private theorem transfer (A B E : ℕ → Finset ℕ) (cover : ∀ X, A X ⊆ B X ∪ E X)
    (thin : ∀ b : ℕ, ∃ U : ℕ, ∀ X ≥ U, b*(E X).card ≤ X) :
    Frequent A → Frequent B := by
  rintro ⟨c, hc, many⟩
  obtain ⟨U, hU⟩ := thin (2*c)
  refine ⟨2*c,by omega,fun L => ?_⟩
  obtain ⟨X, large, hit⟩ := many (L+U)
  have size := Nat.mul_le_mul_left (2*c) ((card_le_card (cover X)).trans (card_union_le ..))
  rw [Nat.mul_add] at size
  have double := Nat.mul_lt_mul_of_pos_left hit (by decide : 0 < 2)
  rw [← Nat.mul_assoc] at double
  have err := hU X (by omega)
  exact ⟨X,by omega,by omega⟩

theorem frequency_iff (k C d : ℕ) (hC : 0<C) (hd : 0<d) (mark : ℕ → Prop) [DecidablePred mark] :
    Frequent (fun X => (rawStarts k d X).filter mark) ↔
    Frequent (fun X => (normalizedStarts k C d X).filter mark) := by
  classical
  let raw (a : ℕ) := ∀ j ≤ k, ∀ q ∈ (a+d*j).primeFactors, q^3 ≤ a+d*j
  let norm (a : ℕ) := ∀ j ≤ k, ∀ q ∈ (a+d*j).primeFactors, d*q^3 ≤ C*(a+d*j)
  let l := d*(C^2+10)
  let E (X : ℕ) := (range l) ∪ ((range X).filter fun a => ¬ (raw a ↔ norm a))
  have thin (b : ℕ) : ∃ U : ℕ, ∀ X ≥ U, b*(E X).card ≤ X := by
    obtain ⟨U, cap⟩ := CarryPrimeStrip.normalized_change k C d (2*b) hC hd
    refine ⟨U + 2*b*l, fun X hX => ?_⟩
    have size := Nat.mul_le_mul_left (2*b) (card_union_le (range l)
      ((range X).filter fun a => ¬ (raw a ↔ norm a)))
    rw [card_range, Nat.mul_add] at size
    have tail : 2*b*((range X).filter fun a => ¬ (raw a ↔ norm a)).card ≤ X := cap X (by omega)
    change 2*b*(E X).card ≤ _ at size
    rw [Nat.mul_assoc 2 b (E X).card] at size
    omega
  constructor
  · apply transfer _ _ E _ thin
    intro X a ha
    obtain ⟨hraw, hm⟩ := mem_filter.mp ha
    obtain ⟨hx, hr⟩ := mem_filter.mp hraw
    have ax := mem_range.mp hx
    by_cases lower : l ≤ a
    · by_cases yn : norm a
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lower, ax⟩,yn⟩,hm⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,fun e => yn (e.mp hr)⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_range.mpr (by omega)))
  · apply transfer _ _ E _ thin
    intro X a ha
    obtain ⟨hnorm, hm⟩ := mem_filter.mp ha
    obtain ⟨hin, hn⟩ := mem_filter.mp hnorm
    have ax := mem_range.mpr (mem_Ico.mp hin).2
    by_cases yr : raw a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ax,yr⟩,hm⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ax,fun e => yr (e.mpr hn)⟩))

theorem common_prime_iff_registry :
    CommonPrime ↔ OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4_H1_R1.H2 := by
  change CommonPrime ↔ ∀ k C d : ℕ, 0 < C → 1 < d → Frequent (normalizedStarts k C d) →
    ∃ p ∈ d.primeFactors, Frequent (fun X => (normalizedStarts k C d X).filter fun a => p ∣ a)
  constructor
  · intro h k C d hC hd dense
    have dd : 0 < d := by omega
    have eq : Frequent (rawStarts k d) ↔ Frequent (normalizedStarts k C d) := by
      simpa only [filter_true] using frequency_iff k C d hC dd (fun _ => True)
    obtain ⟨p, hp, rich⟩ := h k d hd (eq.mpr dense)
    refine ⟨p,hp,?_⟩
    exact (frequency_iff k C d hC dd (fun a => p ∣ a)).mp rich
  · intro h k d hd dense
    have dd : 0 < d := by omega
    have eq : Frequent (rawStarts k d) ↔ Frequent (normalizedStarts k d d) := by
      simpa only [filter_true] using frequency_iff k d d dd dd (fun _ => True)
    obtain ⟨p, hp, rich⟩ := h k d d dd hd (eq.mp dense)
    refine ⟨p,hp,?_⟩
    exact (frequency_iff k d d dd dd (fun a => p ∣ a)).mpr rich


/-- A positive upper density of nonprimitive starts along the recurring step,
with its prime factor allowed to vary with the start. -/
def NonprimitiveStarts : Prop :=
  ∀ k d : ℕ, 1 < d → Frequent (rawStarts k d) →
    Frequent (fun X => (rawStarts k d X).filter fun a => ¬ a.Coprime d)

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

theorem nonprimitive_iff_registry :
    NonprimitiveStarts ↔ OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4_H1_R1.H2 := by
  rw [← common_prime_iff_registry]
  constructor
  · intro all k d hd dense
    let A (p X : ℕ) := (rawStarts k d X).filter fun a => p ∣ a
    have tag : Frequent (fun X => d.primeFactors.biUnion fun p => A p X) := by
      apply frequent_mono _ (all k d hd dense)
      intro X a ha
      obtain ⟨hr,hn⟩ := mem_filter.mp ha
      obtain ⟨p,pp,pa,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩,
        mem_filter.mpr ⟨hr,pa⟩⟩
    exact frequent_biUnion d.primeFactors A tag
  · intro all k d hd dense
    obtain ⟨p,hp,many⟩ := all k d hd dense
    apply frequent_mono _ many
    intro X a ha
    obtain ⟨hr,pa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hr,Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,pa,Nat.dvd_of_mem_primeFactors hp⟩⟩

end CarryRawSmoothStep
