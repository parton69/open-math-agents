import FullBand
import FullComplement
import Conclusions
import SmallA
import AllEight

/-! The entire odd 257 seed and its complement supply the two enclosures used by the finite search. -/
namespace OMA.UnitaryForest.Base10
open Finset

set_option maxRecDepth 8192 in
private theorem large_e {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) (h5 : 5∈simple n 257) (h19 : 19∈simple n 257) :
    1024≤n.factorization 257 := by
  have h512 := nine_dyadic hn hs he h5 h19
  have hepos := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 257).mpr rfl).2.2
  by_contra! hlt
  have hsmall : n.factorization 257=512 := by omega
  obtain ⟨C,start⟩ := system257 hn hs
  have hqd : 40961∣1+257^n.factorization 257 := by rw [hsmall];decide
  have hq := (start 40961 (by norm_num) (by decide) (by decide) hqd).1
  have bad := C.unique 3 Nat.prime_three (by decide) (by decide) 40961 hq 5 h5 (by decide) (by decide)
  omega

set_option maxRecDepth 8192 in
theorem full_unitary_allocation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) (hev : Even (n.factorization 257)) (d5 : 5∣n) :
    ∃ F G : Finset ℕ, ∃ d : ℕ, StableConfig (simple n 257) F G ∧ 1≤d ∧ d≤n.factorization 257 ∧
      (257^d).log2≤padicValNat 2 n ∧ (d≤1024 → U d ≤ mass F ∧ mass F≤Uinf d) ∧
      (2^(padicValNat 2 n)+1)*(∏p∈G,(p+1))=
        2^(padicValNat 2 n-(257^d).log2)*257^d*(∏p∈G,p) := by
  let P := simple n 257
  let e := n.factorization 257
  let a := n.factorization 2
  have haeq : a=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm := (large_or_eight hn hs ha d5).resolve_left (eight_impossible_all hn hs hev)
  have hcore := forced257 hn hs (by omega)
  have memP {q : ℕ} (hq : q.Prime) (h2 : q≠2) (hz : q≠257) (hd : q∣n) : q∈P := by
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩⟩,by simpa using hz⟩
  have h5 := memP (by decide : Nat.Prime 5) (by decide) (by decide) d5
  have h19 := memP (by decide : Nat.Prime 19) (by decide) (by decide) hcore.2.2.2.2.1
  have h512:=nine_dyadic hn hs hev h5 h19
  have hE : 1024≤e := large_e hn hs hev h5 h19
  obtain ⟨C,lo,hi⟩ := prepareTight hn hs hm ((by decide : 8∣512).trans h512)
  obtain ⟨F,G,H,hnon,hsq⟩ := full_source_partition hn hs
  have hprod : mass P=mass F*mass G := by change mass (simple n 257)=_;rw [←H.union_eq,mass,Finset.prod_union H.disjoint]
  have SC : StableConfig P F G := ⟨C,H.left_ctx,H.right_ctx,H.disjoint,H.union_eq,H.same_color,allowed C h5,
    hprod ▸ lo,hprod ▸ hi⟩
  let t:=(∏p∈F,(p+1)).factorization 2
  let j:=(∏p∈F,(p+1)).factorization 257
  have hzP : 257∉P := by simp [P,simple]
  have hr := Nat.prod_primeFactors_of_squarefree hsq
  have hnat := H.telescope hzP
  rw [hr] at hnat
  have hw := H.weight_eq hzP
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hr
  push_cast at hcast
  rw [hcast] at hw
  change (sourceOdd e:ℚ)*mass F=2^t*(257:ℚ)^j at hw
  have hM : 0<(sourceOdd e:ℚ) := by
    have h1 := sourceOdd_twice e
    have hp : 0 < 257^e := by positivity
    have hh : 0 < sourceOdd e := by clear * - h1 hp;omega
    exact_mod_cast hh
  have lower: (sourceOdd e:ℚ)≤2^t*(257:ℚ)^j := by rw [←hw];exact le_mul_of_one_le_right hM.le (mass_one F)
  have upper: 2^t*(257:ℚ)^j<2*(sourceOdd e:ℚ) := by
    rw [←hw,mul_comm (2:ℚ)]
    apply mul_lt_mul_of_pos_left _ hM
    exact (le_mul_of_one_le_right (zero_le_one.trans (mass_one F)) (mass_one G)).trans_lt SC.upper
  obtain ⟨d,hd,hde,ht⟩ := full_charge_deficit (H.two_order_pos hnon) (by exact_mod_cast lower) (by exact_mod_cast upper)
  obtain ⟨hpr,hbal⟩ := balance257 hn hs
  have sub : F⊆P := by change F⊆simple n 257;rw [←H.union_eq];exact subset_union_left
  have htime : t≤a := full_charge_time hpr sub hbal
  refine ⟨F,G,d,SC,hd,by omega,by omega,?_,?_⟩
  · intro hdd
    have hh := full_interval hE hde ht hw
    exact ⟨hh.2 hdd,hh.1⟩
  · rw [←haeq,←ht]
    exact full_complement H hpr hbal hnat htime hde

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.full_unitary_allocation
