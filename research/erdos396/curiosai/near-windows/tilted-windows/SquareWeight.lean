import Mathlib

/-! The square weight used in the fixed-window mixed-moment proof. -/
namespace CurioSAI.CarryWindow

/-- Outside the successful event the summand is nonpositive. -/
theorem pointwise {h s w m : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hm : s < h → w ≤ m) :
    (h-s)*w ≤ if s < h then h*m else 0 := by
  split_ifs with ht
  · calc
      (h-s)*w ≤ h*w := mul_le_mul_of_nonneg_right (by linarith) hw
      _ ≤ h*m := mul_le_mul_of_nonneg_left (hm ht) hh
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hw

/-- The signed expectation after substituting the five arithmetic moments. -/
theorem moment_identity (h a l v k : ℝ) :
    h*(a^2+h*v) -
      (a^2*(h*l)-2*a*(h*v)+(h*l)*(h*v)+h*k) =
    h*(2*a*v-k-(l-1)*(a^2+h*v)) := by ring

/-- A single certified set of rounded constants at the longest window. -/
theorem numerical_gap_133 {v k l : ℝ}
    (vl : 0.04347619710054017 ≤ v)
    (kh : k ≤ 0.02994663914943287) (lh : l ≤ 1.015667845736878) :
    5.50 / 10^9 * 133^2 <
      2*(111/40)*v-k-(l-1)*((111/40)^2+133*v) := by
  have p : (0:ℝ) ≤ (111/40)^2+133*v := by linarith
  have q := mul_le_mul_of_nonneg_right (show l-1 ≤ 0.015667845736878 by linarith) p
  linarith

end CurioSAI.CarryWindow

#print axioms CurioSAI.CarryWindow.pointwise
#print axioms CurioSAI.CarryWindow.moment_identity
#print axioms CurioSAI.CarryWindow.numerical_gap_133
