import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
import VariableCArithmetic
import BelowCubeArithmetic

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2

theorem solved_H1 : H1 := by
  intro x c p q description
  rcases description with ⟨hc,window,pdef,qdef⟩ | ⟨hc,window,pdef,qdef⟩
  · exact WeirdAbundance.VariableCArithmetic.arithmetic_nat x c p q hc window pdef qdef
  · exact WeirdAbundance.BelowCubeArithmetic.arithmetic_nat x c p q hc window pdef qdef

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2

/-- The same fully rooted target guard used by the platform checker. -/
example : _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H1 →
    _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H2 →
    _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3.H2 :=
  _root_.OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.main

#print axioms OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.main
#print axioms OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.solved_H1
