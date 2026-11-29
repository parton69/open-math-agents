import ColorPartition
import Tight

/-! Descendants of the entire 257-source give an exact hereditary allocation for every exponent.
The two-source formulation was studied independently in the event reduction of RGerhardt-Pressmind. -/
namespace OMA.UnitaryForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq)

def sourceOdd (e : ℕ) := (257^e+1)/2

theorem sourceOdd_twice (e : ℕ) : 2*sourceOdd e=1+257^e := by
  have h : 257^e%4=1 := by rw [Nat.pow_mod];simp
  unfold sourceOdd
  omega

theorem sourceOdd_odd (e : ℕ) : ¬2∣sourceOdd e := by
  have h : 257^e%4=1 := by rw [Nat.pow_mod];simp
  unfold sourceOdd
  omega

theorem full_source_partition {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    ∃ F G : Finset ℕ, ForestPartition (simple n 257) (sourceOdd (n.factorization 257)).primeFactors F G 257 ∧
    (sourceOdd (n.factorization 257)).primeFactors.Nonempty ∧
    Squarefree (sourceOdd (n.factorization 257)) := by
  let e := n.factorization 257
  let M := sourceOdd e
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hz : Nat.Prime 257 := by norm_num
  have hE : 2≤e := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 257).mpr rfl).2.2
  have hM : 2*M=1+257^e := sourceOdd_twice e
  have hd : M∣1+257^e := hM ▸ dvd_mul_left _ _
  have h2 := sourceOdd_odd e
  have h257 : ¬257∣M := by
    intro hh
    have hb := (Nat.dvd_add_left (dvd_pow_self 257 (by omega : e≠0))).mp (hh.trans hd)
    norm_num at hb
  have hK (c : ℕ) (hc : c.Prime) (h : c∣257^e) : c∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  have hsq : Squarefree M := Nat.squarefree_iff_prime_squarefree.mpr fun p hpr h => by
    have hpd := (dvd_mul_right p p).trans h
    have hp2 : p≠2 := fun he => h2 (he ▸ hpd)
    have hpz : p≠257 := fun he => h257 (he ▸ hpd)
    exact S_sq hp hK bal hpr hp2 (by simpa using hpz) (((h.trans hd).mul_left _).mul_right _)
  obtain ⟨C,start⟩ := system257 hn hs
  have hroot {q : ℕ} (hq : q∈M.primeFactors) :
      q∈simple n 257 ∧ ∀p∈simple n 257, ¬q∣p+1 := by
    have hdq:=Nat.dvd_of_mem_primeFactors hq
    exact start q (Nat.prime_of_mem_primeFactors hq) (fun h => h2 (h ▸ hdq))
      (fun h => h257 (h ▸ hdq)) (hdq.trans hd)
  have hzP : 257∉simple n 257 := by simp [simple]
  obtain ⟨F,G,H⟩ := color_partition C hzP (fun _ h => (hroot h).1)
    (fun _ h => (hroot h).2)
  have hbig : 257^2≤257^e := Nat.pow_le_pow_right (by decide) hE
  have hMbig : 1<M := by norm_num at hbig;omega
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd (by omega : M≠1)
  have hm0 : M≠0 := by omega
  exact ⟨F,G,H,⟨q,Nat.mem_primeFactors.mpr ⟨hq,hdq,hm0⟩⟩,hsq⟩

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.full_source_partition
