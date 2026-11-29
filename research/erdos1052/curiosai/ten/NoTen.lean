import TenPrefixZero
import TightChecked1
import TightChecked2
import TenChecked3
import TenChecked4
import TenChecked5
import TenChecked6
import TenChecked7
import TenChecked8
import TenChecked9
import TenChecked10
import TightChecked11
import TenChecked12
import TenChecked13
import TenChecked14
import TenChecked15
import TenChecked16
import TenChecked17
import TenChecked18
import TenChecked19
import TenChecked20
import TenChecked21
import TenChecked22
import TenChecked23
import TenChecked24
import TenChecked25
import TenChecked26
import TenChecked27
import TenChecked28

/-! Exclusion of ten distinct odd prime factors by ordered prime-power components. -/
namespace OMA.ComponentSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem no_ten_odd_prime_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≠ 10 := by
  intro hc
  obtain ⟨s, hs, ys, ht, hz, ha, hu⟩ := ten_residual hn hc
  suffices fail : PrefixImpossible s from fail _ ys ha hu ht hz
  have listed : tenStates=[tenStates[0]!,tenStates[1]!,tenStates[2]!,tenStates[3]!,tenStates[4]!,tenStates[5]!,tenStates[6]!,tenStates[7]!,tenStates[8]!,tenStates[9]!,tenStates[10]!,tenStates[11]!,tenStates[12]!,tenStates[13]!,tenStates[14]!,tenStates[15]!,tenStates[16]!,tenStates[17]!,tenStates[18]!,tenStates[19]!,tenStates[20]!,tenStates[21]!,tenStates[22]!,tenStates[23]!,tenStates[24]!,tenStates[25]!,tenStates[26]!,tenStates[27]!,tenStates[28]!] := by decide +kernel
  rw [listed] at hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zero_complete
  · exact prefixImpossible_of_tightRange (by decide +kernel) (by decide +kernel) (tight_cases_1)
  · exact prefixImpossible_of_tightRange (by decide +kernel) (by decide +kernel) (tight_cases_2)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_3)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_4)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_5)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_6)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_7)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_8)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_9)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_10)
  · exact prefixImpossible_of_tightRange (by decide +kernel) (by decide +kernel) (tight_cases_11)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_12)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_13)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_14)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_15)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_16)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_17)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_18)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_19)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_20)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_21)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_22)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_23)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_24)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_25)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_26)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_27)
  · exact prefixImpossible_of_tenRange (by decide +kernel) (by decide +kernel) (cases_28)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.no_ten_odd_prime_divisors
