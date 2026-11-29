import ElevenVerified
/-! Independent audit against the original definition, including the equivalent total-prime count. -/
namespace OMA.ComponentSearch
theorem eleven_audit_total (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=12) ↔ n=146361946186458562560000 := by
  have he (hn : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  constructor
  · rintro ⟨hn,hc⟩
    exact (unitary_perfect_eleven_odd_iff n).mp ⟨hn, by
      rw [Finset.card_erase_of_mem (he hn),hc]⟩
  · intro h
    obtain ⟨hn,hc⟩ := (unitary_perfect_eleven_odd_iff n).mpr h
    rw [Finset.card_erase_of_mem (he hn)] at hc
    exact ⟨hn, by omega⟩
end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.eleven_audit_total
