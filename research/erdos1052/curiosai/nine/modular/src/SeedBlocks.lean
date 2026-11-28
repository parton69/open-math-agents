import EvenSeed
import Blocks

/-! Inexpensive capacity tests for composite divisors of the new denominator. -/
namespace OMA.ComponentSearch

def blockOverflow (k Q : ℕ) (blocks : List ℕ) : Bool :=
  decide (k < blocks.length) && blocks.all (fun d => 1 < d && Q%d == 0)
    && decide (blocks.Pairwise Nat.Coprime)

theorem blockOverflow_false {k lo P Q : ℕ} {used xs ds : List ℕ}
    (h : Tail k lo P Q used xs) (hc : Q.Coprime P) : blockOverflow k Q ds = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [blockOverflow,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hl,hd⟩,hc'⟩ := hh
  have H := blocks_count_le h hc (ds := ds) (fun d hd' => by
    have he := List.all_eq_true.mp hd d hd'
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
    exact ⟨he.1,Nat.dvd_of_mod_eq_zero he.2⟩) hc'
  omega

def seedCheck (guess : ℕ → ℕ → ℕ → ℕ → ℕ) (q P Q a : ℕ) (hs : List ℕ × List ℕ) : Bool :=
  let z := 2^a
  let g := (P*z).gcd (Q*(z+1))
  blockOverflow 5 (Q*(z+1)/g) hs.2 || seedReject guess q P Q a hs.1

theorem seedCheck_false {guess : ℕ → ℕ → ℕ → ℕ → ℕ} {q P Q a : ℕ} {xs : List ℕ}
    {hs : List ℕ × List ℕ}
    (ht : Tail 6 (q+1) P Q [3,5,7,q] xs) (hz : 2^a ∈ xs) (ha : 0<a)
    (hQ : 0<Q) (hq : q.Prime) (hh : primeList hs.1)
    (hP : ∀ p, p.Prime → p ∣ P → p ∈ [3,5,7,q]) :
    seedCheck guess q P Q a hs = false := by
  have hn := tail_remove_reduced ht hz hQ
  have hg := Nat.gcd_pos_of_pos_right (P*2^a) (Nat.mul_pos hQ (Nat.succ_pos (2^a)))
  have hb := blockOverflow_false (ds := hs.2) hn (Nat.coprime_div_gcd_div_gcd hg).symm
  simpa only [seedCheck,hb,Bool.false_or] using seedReject_false ht hz ha hQ hq hh hP

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.seedCheck_false
