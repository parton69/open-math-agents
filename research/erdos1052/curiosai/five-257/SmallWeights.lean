import StableExclusion
import CompanionReconstruction
import FullUnitary
import PeerSourceAllocation

/-! The finite range j≤1024 of the normalized dyadic endpoint from
RGerhardt-Pressmind, Left to Solve PR #45660, is empty. The comparison of
allocations uses that reduction's source_unique theorem at upstream head
520683054967bd3f3a6eac208623c61d49deed34. -/
namespace OMA.UnitaryForest.Base10
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique)

theorem small_weight_empty {j a e j' : ℕ} {X Y : Finset ℕ} (hj : j≤1024)
    (ha : a%16=8) (da : (257^j).log2≤a) (ep : 0<e) (ee : Even e) (jj : j+j'=e)
    (xy : Disjoint X Y) (five : 5∈X ∨ 5∈Y)
    (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^j).log2)*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^((257^j).log2+1)*257^j'*(∏p∈Y,p)) : False := by
  obtain ⟨n,hn,hs,fa,fe,_,d5⟩ := companion_reconstruction ha da ep ee jj xy five xp yp bx by'
  have modn : padicValNat 2 n%16=8 := fa ▸ ha
  have evenn : Even (n.factorization 257) := fe ▸ ee
  obtain ⟨F,G,d,C,hd,_,_,band,bg⟩ := full_unitary_allocation hn hs modn evenn d5
  have gp (p : ℕ) (hp : p∈G) : p.Prime ∧ p≠2 ∧ p≠257 := by
    have mp := C.rsub hp
    refine ⟨(C.ctx.primes p mp).1,(C.ctx.primes p mp).2,?_⟩
    exact fun h => (Finset.mem_filter.mp mp).2 (Finset.mem_singleton.mpr h)
  rw [fa] at bg
  obtain ⟨_,_,jd⟩ := source_unique xp gp bx bg
  have dsmall : d≤1024 := jd ▸ hj
  exact stable_no_small C hd dsmall (band dsmall) (core_prefix hn hs modn evenn d5)

theorem small_weight_endpoint (j : ℕ) (hj : j≤1024) : ∃ A : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
    let d := (257^j).log2
    a%16=8 → d≤a →
    (∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠257) →
    (∃ (e j' : ℕ) (Y : Finset ℕ),
      0 < e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀ p ∈ Y, p.Prime ∧ p≠2 ∧ p≠257) ∧
      (257^e+1)*(∏ p ∈ Y, (p+1))=2^(d+1)*257^j'*(∏ p ∈ Y, p)) →
    (2^a+1)*(∏ p ∈ X, (p+1))=2^(a-d)*257^j*(∏ p ∈ X, p) → a≤A := by
  refine ⟨0,?_⟩
  intro a X
  dsimp only
  intro ha da xp comp bx
  obtain ⟨e,j',Y,ep,ee,jj,xy,five,yp,by'⟩ := comp
  exact (small_weight_empty hj ha da ep ee jj xy five xp yp bx by').elim

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.small_weight_empty
#print axioms OMA.UnitaryForest.Base10.small_weight_endpoint
