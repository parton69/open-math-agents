import PackedVariationData

/-! Complete finite coefficient and scalar-product verification. -/
namespace CurioSAI.PackedDual.Variation
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem sizes : sizeOK table=true := by decide +kernel
theorem p0 : page table 0=true := by decide +kernel
theorem p1 : page table 1=true := by decide +kernel
theorem p2 : page table 2=true := by decide +kernel
theorem p3 : page table 3=true := by decide +kernel
theorem p4 : page table 4=true := by decide +kernel
theorem p5 : page table 5=true := by decide +kernel
theorem p6 : page table 6=true := by decide +kernel
theorem p7 : page table 7=true := by decide +kernel
theorem p8 : page table 8=true := by decide +kernel
theorem p9 : page table 9=true := by decide +kernel
theorem p10 : page table 10=true := by decide +kernel
theorem p11 : page table 11=true := by decide +kernel
theorem p12 : page table 12=true := by decide +kernel
theorem p13 : page table 13=true := by decide +kernel
theorem p14 : page table 14=true := by decide +kernel
theorem p15 : page table 15=true := by decide +kernel
theorem pages (k : Nat) (hk : k<16) : page table k=true := by
  interval_cases k
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
theorem checked (i j : Nat) (hi : i<128) (hj : j<128) :
    polynomial table i = (get table.envelopes i:ℤ) ∧ column table i = get table.columns i ∧
    total table i = get table.totals i ∧ score table i j ≤ table.denominator*cost table i j+table.error :=
  bounds_of_pages table pages i j hi hj
#print axioms checked
end CurioSAI.PackedDual.Variation
