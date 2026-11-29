import ColorTen
import ColorSetup
import SmallA
import AllEight

/-! The genuine exceptional-exponent hypothesis supplies all data for the finite two-color search. -/
namespace OMA.UnitaryForest.Base10

theorem unitary_config {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=1024*v) (hv : Odd v)
    (ha : padicValNat 2 n%16=8) (d5 : 5∣n) :
    ∃ F G, Config (simple n 257) F G := by
  have hev : Even (n.factorization 257) := ⟨512*v,by omega⟩
  have he8 : 8∣n.factorization 257 := ⟨128*v,by omega⟩
  have hm := (large_or_eight hn hs ha d5).resolve_left (eight_impossible_all hn hs hev)
  obtain ⟨C,lo,hi⟩ := prepareTight hn hs hm he8
  obtain ⟨F,G,τ,j,H,hτ,hw⟩ := cofactor_color_ten hn hs he hv
  have prod_eq : mass (simple n 257) = mass F*mass G := by
    rw [←H.union_eq,mass,Finset.prod_union H.disjoint]
  have h5 : 5∈simple n 257 := by
    simp only [simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d5,hn.2.ne'⟩⟩,by decide⟩
  refine ⟨F,G,C,H.left_ctx,H.right_ctx,H.disjoint,H.union_eq,H.same_color,allowed C h5,?_,?_,τ,j,hτ,?_⟩
  · rw [←prod_eq]; exact lo
  · rw [←prod_eq]; exact hi
  · push_cast
    simpa only [mass,M,mul_comm (∏p∈F,weight p)] using hw

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.unitary_config
