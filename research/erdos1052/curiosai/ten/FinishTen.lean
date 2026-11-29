import TightSeed
import TenRange

/-! A checked exponent interval excludes a complete sorted component prefix. -/
namespace OMA.ComponentSearch

def PrefixImpossible (s : PrefixState) : Prop :=
  ∀ a ys, 9 ≤ a → a ≤ (residualCap 7 s.den).log2 → s.tracks 512 7 ys → 2^a ∈ ys → False

theorem prefixImpossible_of_tenRange {s : PrefixState} {hi : ℕ} (hs : s∈tenStates)
    (hcap : (residualCap 7 s.den).log2 < hi) (hr : TenRange s 9 hi) : PrefixImpossible s := by
  intro a ys ha hu ht hz
  have hyes := hr a ha (hu.trans_lt hcap)
  have hno := checkTenSeed_false (bs:=tenBlocks s a) (guess:=tenGuess)
    hs ht hz (by omega) (tenGoodSeeds_prime s a)
  exact Bool.noConfusion (hyes.symm.trans hno)

theorem prefixImpossible_of_tightRange {s : PrefixState} {hi : ℕ} (hs : s∈tenStates)
    (hcap : (residualCap 7 s.den).log2 < hi) (hr : TightRange s 9 hi) : PrefixImpossible s := by
  intro a ys ha hu ht hz
  have hyes := hr a ha (hu.trans_lt hcap)
  have hno := checkTightSeed_false (bs:=tenBlocks s a) (guess:=tenGuess)
    hs ht hz (by omega) (tenGoodSeeds_prime s a)
  exact Bool.noConfusion (hyes.symm.trans hno)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.prefixImpossible_of_tightRange
