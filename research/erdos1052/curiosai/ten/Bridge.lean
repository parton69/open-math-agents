import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Sorted prime-power components and the equation used by the exhaustive component search. -/
namespace OMA.ComponentSearch

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_primeFactors_pow_self prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

def components (n : ℕ) : Finset ℕ := n.primeFactors.image fun p => p ^ n.factorization p

def componentList (n : ℕ) : List ℕ := (components n).sort

theorem component_minFac {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (p ^ n.factorization p).minFac = p := by
  apply (Nat.prime_of_mem_primeFactors hp).pow_minFac
  apply Finsupp.mem_support_iff.mp
  rwa [Nat.support_factorization]

theorem component_inj {n : ℕ} :
    Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq he
  simpa only [component_minFac hp, component_minFac hq] using congrArg Nat.minFac he

theorem mem_componentList {x n : ℕ} :
    x ∈ componentList n ↔ ∃ p ∈ n.primeFactors, p ^ n.factorization p = x := by
  simp [componentList,components]

theorem prod_map_componentList (n : ℕ) (f : ℕ → ℕ) :
    ((componentList n).map f).prod = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  unfold componentList
  rw [← List.prod_toFinset f ((components n).sort_nodup (· ≤ ·))]
  simp only [sort_toFinset,components]
  exact prod_image component_inj

/-- The list data used to enumerate unitary perfect numbers with b odd prime factors. -/
structure Valid (b : ℕ) (L : List ℕ) : Prop where
  increasing : L.Pairwise (· < ·)
  length_eq : L.length = b+1
  primePower : ∀ x ∈ L, IsPrimePow x
  ge_two : ∀ x ∈ L, 2 ≤ x
  distinctBases : (L.map Nat.minFac).Nodup
  containsTwo : 2 ∈ L.map Nat.minFac
  balance : (L.map (·+1)).prod = 2 * L.prod

theorem prod_componentList {n : ℕ} (hn : n ≠ 0) : (componentList n).prod = n := by
  simpa using (prod_map_componentList n id).trans (prod_primeFactors_pow_self hn)

theorem component_spec {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) : Valid b (componentList n) := by
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hpowers : ∀ x ∈ componentList n, IsPrimePow x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_componentList.mp hx
    apply (isPrimePow_nat_iff _).mpr
    refine ⟨p,_,Nat.prime_of_mem_primeFactors hp,?_,rfl⟩
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  refine ⟨(components n).sortedLT_sort.pairwise, ?_, hpowers, ?_, ?_, ?_, ?_⟩
  · rw [componentList, length_sort, components, card_image_of_injOn component_inj]
    have := card_erase_add_one htwo
    omega
  · intro x hx
    exact (hpowers x hx).one_lt
  · apply List.Nodup.map_on _ ((components n).sort_nodup _)
    intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := mem_componentList.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_componentList.mp hy
    rw [component_minFac hp,component_minFac hq] at he
    rw [he]
  · exact List.mem_map.mpr ⟨_,mem_componentList.mpr ⟨2,htwo,rfl⟩,component_minFac htwo⟩
  · rw [prod_componentList h.2.ne',prod_map_componentList]
    simpa only [add_comm] using prod_eq_two_mul h

theorem lower_bound_two {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) :
    b - 1 ≤ n.factorization 2 := by
  let v := fun q : ℕ => (1 + q ^ n.factorization q).factorization 2
  have hl : b ≤ ∑ q ∈ n.primeFactors, v q := by
    calc
      b = ∑ _q ∈ n.primeFactors.erase 2, 1 := by simp [hb]
      _ ≤ ∑ q ∈ n.primeFactors.erase 2, v q := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp2,hm⟩ := mem_erase.mp hp
        have ho := ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hp2).pow (n := n.factorization p)
        apply Nat.prime_two.dvd_iff_one_le_factorization (by positivity) |>.mp
        simpa [add_comm] using even_iff_two_dvd.mp ho.add_one
      _ ≤ ∑ q ∈ n.primeFactors, v q := sum_le_sum_of_subset (erase_subset _ _)
  dsimp [v] at hl
  rw [← Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul h,
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at hl
  omega

end OMA.ComponentSearch

#print axioms OMA.ComponentSearch.component_spec
