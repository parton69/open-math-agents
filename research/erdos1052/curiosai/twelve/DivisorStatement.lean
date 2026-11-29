import TwelveTerminalR78f222c054ec

/-! Express the exclusion using only positive divisors, primality and oddness. -/
namespace OMA.ComponentSearch.StatementAudit

open scoped BigOperators

theorem no_twelve_from_divisor_sum {n : ℕ} (hn : 0 < n)
    (hsum : (∑ d ∈ (Finset.Ico 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d) = n) :
    ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ Odd p ∧ p ∣ n)).card ≠ 12 := by
  have hsupport : (Finset.Icc 1 n).filter (fun p => p.Prime ∧ Odd p ∧ p ∣ n) =
      n.primeFactors.erase 2 := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hp, hodd, hd⟩
      refine ⟨?_, hp, hd, hn.ne'⟩
      rintro rfl
      exact (by decide : ¬ Odd (2 : ℕ)) hodd
    · rintro ⟨hne, hp, hd, _⟩
      exact ⟨⟨hp.one_lt.le, Nat.le_of_dvd hn hd⟩, hp, hp.eq_two_or_odd'.resolve_left hne, hd⟩
  rw [hsupport]
  exact RefinedR78f222c054ec.no_twelve_odd_prime_divisors ⟨hsum, hn⟩

end OMA.ComponentSearch.StatementAudit

#print axioms OMA.ComponentSearch.StatementAudit.no_twelve_from_divisor_sum
