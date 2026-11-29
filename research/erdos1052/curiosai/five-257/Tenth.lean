import StableExclusion
import ColorConfigTen
import FullBand

/-! The minimal cofactor of 257^1024+1 dissipates at most 1024 charge units.
The uniform forest exclusion therefore rules out every odd multiple of 1024
as the exponent of 257 on the five-divisor branch. -/
namespace OMA.UnitaryForest.Base10

set_option maxRecDepth 8192 in
private theorem upper_1024 {d : ℕ} (hd : d≤1024) : U d ≤ Uinf d := by
  have eqm : (sourceOdd 1024:ℚ)*U d=2^((257^d).log2)*(257:ℚ)^(1024-d) := by
    have hn : (M:ℚ)≠0 := by exact_mod_cast (by decide : M≠0)
    change (M:ℚ)*((((2^(257^d).log2*257^(1024-d):ℕ):ℚ))/(M:ℚ))=_
    push_cast
    field_simp
  exact (full_interval (by decide : 1024≤1024) (show d+(1024-d)=1024 by omega) rfl eqm).1

theorem minimal_excludes_ten {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) (d5 : 5∣n)
    (hv : Odd v) (he : n.factorization 257=1024*v) : False := by
  obtain ⟨F,G,C⟩ := unitary_config hn hs he hv ha d5
  obtain ⟨t,j,ht,b⟩ := C.charge
  obtain ⟨d,hd,hlim,hm⟩ := ratio_of_charge ht b C.upper
  have SC : StableConfig (simple n 257) F G :=
    ⟨C.ctx,C.left,C.right,C.disjoint,C.union_eq,C.same,C.eligible,C.lower,C.upper⟩
  exact stable_no_small SC hd hlim ⟨hm.ge,hm.le.trans (upper_1024 hlim)⟩
    (core_prefix hn hs ha ⟨512*v,by omega⟩ d5)

end OMA.UnitaryForest.Base10
#print axioms OMA.UnitaryForest.Base10.minimal_excludes_ten
