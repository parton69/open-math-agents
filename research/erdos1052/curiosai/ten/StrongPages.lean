import StrongSeed

/-! Short pages of kernel reductions for the most expensive residual nodes. -/
namespace OMA.ComponentSearch

structure StrongNode where
  lo : ℕ
  p : ℕ
  q : ℕ
  used : List ℕ
  hints : List ℕ
  deriving Repr, DecidableEq, Inhabited

def StrongNode.verified (v : StrongNode) (k : ℕ) :=
  strongReject tenGuess k v.lo v.p v.q v.used v.hints

def StrongNode.advance (v : StrongNode) (x : ℕ) : StrongNode :=
  let g:=(v.p*x).gcd (v.q*(x+1))
  ⟨x+1,v.p*x/g,v.q*(x+1)/g,v.used++[x.minFac],(x+1).primeFactorsList++v.hints⟩

def StrongNode.childOkay (v : StrongNode) (k x : ℕ) : Bool :=
  if fastUsable 0 v.lo v.used x then (v.advance x).verified k else true

def StrongNode.options (v : StrongNode) (k : ℕ) :=
  strongChoices (tenGuess k v.lo v.p v.q) k v.lo v.p v.q (forcedHints v.q v.hints) v.used

theorem strongNode_pages {v : StrongNode} {k : ℕ} {opts : List ℕ}
    (hop : v.options (k+1)=some opts) (hchild : ∀x∈opts,v.childOkay k x=true) :
    v.verified (k+1)=true := by
  unfold StrongNode.verified strongReject
  split
  · rfl
  · dsimp only
    split
    · rfl
    · change (match v.options (k+1) with | none => false | some opts => opts.all (v.childOkay k))=true
      rw [hop]
      exact List.all_eq_true.mpr hchild

def strongStart (s : PrefixState) (a : ℕ) : StrongNode :=
  let z:=2^a
  let g:=(s.num*z).gcd (s.den*(z+1))
  ⟨s.lo,s.num*z/g,s.den*(z+1)/g,s.used++[2],tenGoodSeeds s a⟩

theorem strong_start_valid {s : PrefixState} {a : ℕ} (h : (strongStart s a).verified 6=true) :
    strongCase s a=true := by
  unfold strongCase checkStrongSeed
  dsimp only
  split
  · rfl
  · exact Bool.or_eq_true_iff.mpr (Or.inr h)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.strongNode_pages
