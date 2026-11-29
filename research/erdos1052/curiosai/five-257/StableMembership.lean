import StableConfig
import BandUpper0
import BandUpper1
import BandUpper2
import BandUpper3
import BandUpper4
import BandUpper5
import BandUpper6
import BandUpper7
import BandUpper8
import BandUpper9
import BandUpper10
import BandUpper11
import BandUpper12
import BandUpper13
import BandUpper14
import BandUpper15
import BandUpper16
import BandUpper17
import BandUpper18
import BandUpper19
import BandUpper20
import BandUpper21
import BandUpper22
import BandUpper23
import BandUpper24
import BandUpper25
import BandUpper26
import BandUpper27
import BandUpper28
import BandUpper29
import BandUpper30
import BandUpper31

namespace OMA.UnitaryForest.Base10
theorem all_upper {r : ℕ×ℕ} (hr : r∈allBands) :
    2^((257^r.1).log2+1)*10^24<(r.2+1)*257^r.1 := by
  obtain ⟨ls,hls,hm⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hls
  rcases hls with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact band0_upper _ hm
  · exact band1_upper _ hm
  · exact band2_upper _ hm
  · exact band3_upper _ hm
  · exact band4_upper _ hm
  · exact band5_upper _ hm
  · exact band6_upper _ hm
  · exact band7_upper _ hm
  · exact band8_upper _ hm
  · exact band9_upper _ hm
  · exact band10_upper _ hm
  · exact band11_upper _ hm
  · exact band12_upper _ hm
  · exact band13_upper _ hm
  · exact band14_upper _ hm
  · exact band15_upper _ hm
  · exact band16_upper _ hm
  · exact band17_upper _ hm
  · exact band18_upper _ hm
  · exact band19_upper _ hm
  · exact band20_upper _ hm
  · exact band21_upper _ hm
  · exact band22_upper _ hm
  · exact band23_upper _ hm
  · exact band24_upper _ hm
  · exact band25_upper _ hm
  · exact band26_upper _ hm
  · exact band27_upper _ hm
  · exact band28_upper _ hm
  · exact band29_upper _ hm
  · exact band30_upper _ hm
  · exact band31_upper _ hm
theorem StableConfig.mem_stable {P F G : Finset ℕ} (C : StableConfig P F G) {d N : ℕ} {x y : List ℕ}
    (hd : 1≤d) (he : d≤1024) (band : U d≤ mass F ∧ mass F≤ Uinf d) (sx : St F x N) (sy : St G y N) :
    d∈viableBands x y := by
  have inRange : d∈allBands.map Prod.fst := by
    rw [indices]; exact List.mem_range'_1.mpr ⟨hd,by omega⟩
  obtain ⟨⟨d',l⟩,hl,hde⟩ := List.mem_map.mp inRange
  change d'=d at hde
  subst d'
  have lo := (outward (allBands_checked hl)).1.trans band.1
  have hk := all_upper hl
  have hi : Uinf d < ((l:ℚ)+1)/10^24 := by
    apply (div_lt_div_iff₀ (by positivity : (0:ℚ)<(257^d:ℕ)) (by norm_num : (0:ℚ)<10^24)).mpr
    exact_mod_cast hk
  have ys : mass F*score y<2 :=
    (mul_le_mul_of_nonneg_left (score_below sy) (by linarith [mass_one F])).trans_lt C.upper
  have test := rounded_mass (fun p hp => (C.left.primes p (sx.subset p hp)).1.pos)
    (fun p hp => (C.right.primes p (sy.subset p hp)).1.pos) ⟨lo,band.2.trans_lt hi⟩ (score_below sx) ys
  exact List.mem_map.mpr ⟨(d,l),List.mem_filter.mpr ⟨hl,decide_eq_true test⟩,rfl⟩
end OMA.UnitaryForest.Base10
