import Base10AllBands
import BandMath

namespace OMA.UnitaryForest.Base10

theorem Config.mem_classes {P F G : Finset ℕ} (C : Config P F G) {d N : ℕ} {x y : List ℕ}
    (hd : 1≤d) (he : d≤1024) (hm : mass F=U d) (sx : St F x N) (sy : St G y N) :
    d∈viableBands x y := by
  have inRange : d∈allBands.map Prod.fst := by
    rw [indices]; exact List.mem_range'_1.mpr ⟨hd,by omega⟩
  obtain ⟨⟨d',l⟩,hl,hde⟩ := List.mem_map.mp inRange
  change d'=d at hde
  subst d'
  have hs := outward (allBands_checked hl)
  have xs : score x≤U d := by rw [←hm]; exact score_below sx
  have ys : U d*score y<2 := by
    rw [←hm]
    exact (mul_le_mul_of_nonneg_left (score_below sy) (by linarith [mass_one F])).trans_lt C.upper
  have test := test_rounded (fun p hp => (C.left.primes p (sx.subset p hp)).1.pos)
    (fun p hp => (C.right.primes p (sy.subset p hp)).1.pos) hs xs ys
  exact List.mem_map.mpr ⟨(d,l),List.mem_filter.mpr ⟨hl,decide_eq_true test⟩,rfl⟩

end OMA.UnitaryForest.Base10
