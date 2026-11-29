import SemanticSplit
import ResidualCap

/-! Certify a finite cut of the ordered unitary component search. -/
namespace OMA.ComponentSearch

structure PrefixState where
  lo : ℕ
  num : ℕ
  den : ℕ
  used : List ℕ
  hints : List ℕ
  deriving Repr, DecidableEq, Inhabited

def PrefixState.child (s : PrefixState) (x : ℕ) : PrefixState :=
  let (l,p,q,u,h) := childState s.num s.den s.used s.hints x
  ⟨l,p,q,u,h⟩

def PrefixState.children (minTwo k : ℕ) (s : PrefixState) : Option (List ℕ) :=
  frontier minTwo k s.lo s.num s.den s.used s.hints

def cutStates (minTwo rest : ℕ) : ℕ → PrefixState → Option (List PrefixState)
  | 0, s => if s.children minTwo rest = some [] then some [] else some [s]
  | d+1, s => do
    let opts ← s.children minTwo (rest+d+1)
    let rows ← opts.mapM (fun x => cutStates minTwo rest d (s.child x))
    return rows.flatten

def tenRoot : PrefixState := ⟨2,2,1,[],[2]⟩

end OMA.ComponentSearch
