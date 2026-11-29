import FullCharge

/-! Cancelling the full-257-source telescope in the total balance recovers the
complementary source equation and its actual integer charges. -/
namespace OMA.UnitaryForest
open Finset

theorem full_complement {P R F G : Finset ℕ} {a e t j d : ℕ}
    (H : ForestPartition P R F G 257) (hpos : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (hb : sourceOdd e*(∏p∈F,(p+1))=2^t*257^j*(∏p∈F,p))
    (ha : t≤a) (he : d+j=e) :
    (2^a+1)*(∏p∈G,(p+1))=2^(a-t)*257^d*(∏p∈G,p) := by
  let f := ∏p∈F,p
  let g := ∏p∈G,p
  let v := ∏p∈F,(p+1)
  let w := ∏p∈G,(p+1)
  have hf : 0<f := prod_pos fun p hp => (hpos p (H.union_eq ▸ mem_union_left G hp)).1.pos
  rw [←H.union_eq,Finset.prod_union H.disjoint,Finset.prod_union H.disjoint] at bal
  change (2^a+1)*(1+257^e)*(v*w)=2^(a+1)*257^e*(f*g) at bal
  change sourceOdd e*v=2^t*257^j*f at hb
  let c := 2*(2^t*257^j*f)
  have hcp : 0<c := by dsimp [c]; positivity
  have div2 : 2^(a+1) = 2*2^t*2^(a-t) := by rw [mul_assoc,←pow_add,show t+(a-t)=a by omega,pow_succ']
  have hz : 257^e=257^j*257^d := by rw [←he,pow_add,Nat.mul_comm]
  apply Nat.eq_of_mul_eq_mul_left hcp
  change c*((2^a+1)*w)=c*(2^(a-t)*257^d*g)
  calc
    _ = (2^a+1)*(1+257^e)*(v*w) := by rw [←sourceOdd_twice e];dsimp [c];rw [←hb];ring
    _ = _ := bal
    _ = _ := by rw [div2,hz];dsimp [c];ring

end OMA.UnitaryForest
#print axioms OMA.UnitaryForest.full_complement
