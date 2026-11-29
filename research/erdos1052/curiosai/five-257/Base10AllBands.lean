import Base10Band0
import Base10Band1
import Base10Band2
import Base10Band3
import Base10Band4
import Base10Band5
import Base10Band6
import Base10Band7
import Base10Band8
import Base10Band9
import Base10Band10
import Base10Band11
import Base10Band12
import Base10Band13
import Base10Band14
import Base10Band15
import Base10Band16
import Base10Band17
import Base10Band18
import Base10Band19
import Base10Band20
import Base10Band21
import Base10Band22
import Base10Band23
import Base10Band24
import Base10Band25
import Base10Band26
import Base10Band27
import Base10Band28
import Base10Band29
import Base10Band30
import Base10Band31
import ColorSetup

/-! Enclosure table and fast enumeration of compatible deficit values. -/
namespace OMA.UnitaryForest.Base10
def allBands : List (ℕ × ℕ) := [band0,band1,band2,band3,band4,band5,band6,band7,band8,band9,band10,band11,band12,band13,band14,band15,band16,band17,band18,band19,band20,band21,band22,band23,band24,band25,band26,band27,band28,band29,band30,band31].flatten
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem indices : allBands.map Prod.fst=List.range' 1 1024 := by decide +kernel

theorem allBands_checked {r : ℕ×ℕ} (hr : r∈allBands) : r.2*M≤coef r.1*10^24 ∧ coef r.1*10^24<(r.2+1)*M := by
  obtain ⟨ls,hls,hm⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hls
  rcases hls with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact band0_checked _ hm
  · exact band1_checked _ hm
  · exact band2_checked _ hm
  · exact band3_checked _ hm
  · exact band4_checked _ hm
  · exact band5_checked _ hm
  · exact band6_checked _ hm
  · exact band7_checked _ hm
  · exact band8_checked _ hm
  · exact band9_checked _ hm
  · exact band10_checked _ hm
  · exact band11_checked _ hm
  · exact band12_checked _ hm
  · exact band13_checked _ hm
  · exact band14_checked _ hm
  · exact band15_checked _ hm
  · exact band16_checked _ hm
  · exact band17_checked _ hm
  · exact band18_checked _ hm
  · exact band19_checked _ hm
  · exact band20_checked _ hm
  · exact band21_checked _ hm
  · exact band22_checked _ hm
  · exact band23_checked _ hm
  · exact band24_checked _ hm
  · exact band25_checked _ hm
  · exact band26_checked _ hm
  · exact band27_checked _ hm
  · exact band28_checked _ hm
  · exact band29_checked _ hm
  · exact band30_checked _ hm
  · exact band31_checked _ hm
def viableBands (x y : List ℕ) : List ℕ :=
  let a := numerator x*10^24
  let b := x.prod
  let c := numerator y
  let f := 2*10^24*y.prod
  (allBands.filter fun r => decide (a≤b*(r.2+1) ∧ r.2*c<f)).map Prod.fst

end OMA.UnitaryForest.Base10
