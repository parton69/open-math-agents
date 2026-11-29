import TenTables

/-! Split the remaining exponent verifications into independently checked ranges. -/
namespace OMA.ComponentSearch

def TenRange (s : PrefixState) (lo hi : ℕ) := ∀a, lo≤a → a<hi → tenCase s a=true

theorem tenRange_of_all {s : PrefixState} {lo hi : ℕ}
    (h : (List.range' lo (hi-lo)).all (tenCase s)=true) : TenRange s lo hi := by
  intro a ha hb
  exact List.all_eq_true.mp h a (List.mem_range'_1.mpr ⟨ha,by omega⟩)

theorem tenRange_join {s : PrefixState} {lo mid hi : ℕ}
    (h1 : TenRange s lo mid) (h2 : TenRange s mid hi) : TenRange s lo hi := by
  intro a ha hb
  by_cases h : a < mid
  · exact h1 a ha h
  · exact h2 a (by omega) hb

def failedRange (i lo hi : ℕ) := (List.range' lo (hi-lo)).filter (fun a => !tenCase tenStates[i]! a)

end OMA.ComponentSearch
