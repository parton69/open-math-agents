import SourceReconstruction

/-! A disjoint normalized dyadic equation and odd companion give an actual
unitary-perfect integer with precisely the specified simple support. -/
namespace OMA.UnitaryForest.Base10

set_option maxRecDepth 8192 in
theorem companion_reconstruction {a e j j' d : ℕ} {X Y : Finset ℕ}
    (ha : a%16=8) (da : d≤a) (ep : 0<e) (ee : Even e) (jj : j+j'=e)
    (xy : Disjoint X Y) (five : 5∈X ∨ 5∈Y)
    (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) :
    ∃ n, Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
      padicValNat 2 n=a ∧ n.factorization 257=e ∧ simple n 257=X∪Y ∧ 5∣n := by
  have pr (p : ℕ) (hp : p∈X∪Y) := (Finset.mem_union.mp hp).elim (xp p) (yp p)
  have bal : (2^a+1)*(257^e+1)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := by
    rw [Finset.prod_union xy,Finset.prod_union xy]
    calc
      _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by ring
      _ = (2^(a-d)*2^(d+1))*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [bx,by'];ring
      _ = _ := by rw [←pow_add,←pow_add,jj,show a-d+(d+1)=a+1 by omega]
  obtain ⟨v,h⟩ := ee
  obtain ⟨n,hn,hs,fa,fe,simple_eq⟩ := reconstruct (by omega) (by omega) pr bal
  have m5 : 5∈simple n 257 := simple_eq ▸ Finset.mem_union.mpr five
  exact ⟨n,hn,hs,fa,fe,simple_eq,Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp m5).1).2⟩

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.companion_reconstruction
