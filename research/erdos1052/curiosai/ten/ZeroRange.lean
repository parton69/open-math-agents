import StrongPages
import TightSeed
import TenRange
import FinishTen

/-! Allow each exponent to use its own verified certificate without evaluating the other methods. -/
namespace OMA.ComponentSearch

abbrev zeroState := tenStates[0]!
def zeroCovered (a : ℕ) : Prop :=
  tenCase zeroState a=true ∨ tightCase zeroState a=true ∨ strongCase zeroState a=true

def ZeroRange (lo hi : ℕ) : Prop := ∀a,lo≤a → a<hi → zeroCovered a

theorem zeroOld {lo hi} (h : TenRange zeroState lo hi) : ZeroRange lo hi :=
  fun a ha hb => Or.inl (h a ha hb)
theorem zeroTight {lo hi} (h : TightRange zeroState lo hi) : ZeroRange lo hi :=
  fun a ha hb => Or.inr (Or.inl (h a ha hb))
theorem zeroStrong {lo hi} (h : StrongRange zeroState lo hi) : ZeroRange lo hi :=
  fun a ha hb => Or.inr (Or.inr (h a ha hb))
theorem zeroSingle {a} (h : strongCase zeroState a=true) : ZeroRange a (a+1) := by
  intro k hk ha
  have he : k=a := by omega
  exact Or.inr (Or.inr (he ▸ h))
theorem zeroJoin {lo mid hi} (h : ZeroRange lo mid) (g : ZeroRange mid hi) : ZeroRange lo hi := by
  intro a ha hb
  by_cases he : a < mid
  · exact h a ha he
  · exact g a (by omega) hb

theorem zeroImpossible (h : ZeroRange 9 547) : PrefixImpossible zeroState := by
  intro a ys ha hu ht hz
  have hm : zeroState ∈ tenStates := by decide
  have hcap : (residualCap 7 zeroState.den).log2 < 547 := by decide +kernel
  rcases h a ha (hu.trans_lt hcap) with hh | hh | hh
  · exact Bool.noConfusion (hh.symm.trans (checkTenSeed_false (bs:=tenBlocks zeroState a) (guess:=tenGuess) hm ht hz (by omega) (tenGoodSeeds_prime zeroState a)))
  · exact Bool.noConfusion (hh.symm.trans (checkTightSeed_false (bs:=tenBlocks zeroState a) (guess:=tenGuess) hm ht hz (by omega) (tenGoodSeeds_prime zeroState a)))
  · exact Bool.noConfusion (hh.symm.trans (checkStrongSeed_false (bs:=tenBlocks zeroState a) (guess:=tenGuess) hm ht hz (by omega) (tenGoodSeeds_prime zeroState a)))

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.zeroImpossible
