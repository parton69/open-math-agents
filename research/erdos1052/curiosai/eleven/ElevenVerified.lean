import ElevenFinish
import FXQuick
import FXUsual
import SurfaceAggregate

/-! Classification using the original unitary-perfect definition and eleven distinct odd prime divisors. -/
namespace OMA.ComponentSearch

theorem unitary_perfect_eleven_odd_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.erase 2).card=11) ↔ n=146361946186458562560000 :=
  eleven_iff_of_unique (fun _ h hc => eleven_complete_after_usual fx_quick fx_usual surface_complete h hc) n

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.unitary_perfect_eleven_odd_iff
