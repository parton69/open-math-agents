import StableFam0
import StableFam1
import StableFam2
import StableFam3
import Base10RouteDone
import Conclusions
import AllEight
import SmallA

/-! The quantized two-source forest admits no deficit in the first 1024 classes,
uniformly for all larger repeated-prime exponents. -/
namespace OMA.UnitaryForest.Base10

set_option maxRecDepth 8192 in
theorem core_prefix {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n%16=8)
    (he : Even (n.factorization 257)) (d5 : 5∣n) :
    ∀p∈([3,5,7,19,31,223]:List ℕ), p∈simple n 257 := by
  have hm := (large_or_eight hn hs ha d5).resolve_left (eight_impossible_all hn hs he)
  obtain ⟨_,d3,_,d7,d19,d31,d223⟩ := forced257 hn hs (by omega)
  have member (p : ℕ) (hp : p.Prime) (h2 : p≠2) (hz : p≠257) (h : p∣n) : p∈simple n 257 := by
    simp only [simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨⟨h2,Nat.mem_primeFactors.mpr ⟨hp,h,hn.2.ne'⟩⟩,hz⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> exact member _ (by decide) (by decide) (by decide) (by assumption)

theorem stable_no_small {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ}
    (hd : 1≤d) (he : d≤1024) (hm : U d ≤ mass F ∧ mass F ≤ Uinf d)
    (known : ∀p∈([3,5,7,19,31,223]:List ℕ),p∈P) : False := by
  have eqm : mass P=mass F*mass G := by rw [←C.union_eq,mass,Finset.prod_union C.disjoint]
  have E : ColorEvidence P (2/K) 2 := by
    refine ⟨C.ctx,?_,?_,by norm_num,C.eligible⟩
    · change 2/K ≤ mass P
      rw [eqm]
      exact (div_le_iff₀ (by norm_num : (0:ℚ)<K)).mpr (by linarith only [C.lower])
    · change mass P<2
      rw [eqm]
      exact C.upper
  have st : St P [3,5,7,19,31,223] 2 :=
    ⟨known,by decide,fun p hp h => by have := (C.ctx.primes p hp).1.two_le;omega⟩
  rcases forced_cover E st with ⟨h607,h3967|h4111⟩ | ⟨h991,h1783,h4111,h7927|h8191⟩
  · apply StableFam0.impossible C hd he hm
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact known _ (by decide)
  · apply StableFam1.impossible C hd he hm
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact known _ (by decide)
  · apply StableFam2.impossible C hd he hm
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact known _ (by decide)
  · apply StableFam3.impossible C hd he hm
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact known _ (by decide)

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.stable_no_small
#print axioms OMA.UnitaryForest.Base10.core_prefix
