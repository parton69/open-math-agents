import Replay

/-! Certificate blocks check part of a depth-first search, carrying unfinished branches forward. -/
namespace OMA.UnitaryForest

def blockStep (z k : ℕ) (K : ℚ) (eligible : ℕ → Bool)
    (pending : Option (List Task)) (op : Op) : Option (List Task) :=
  match pending with
  | some (st::todo) => (successor z k K eligible op st).map (·++todo)
  | _ => none

def execute (z k : ℕ) (K : ℚ) (eligible : ℕ → Bool) (src : List Task) (ops : List Op) :=
  ops.foldl (blockStep z k K eligible) (some src)

structure Evidence (z k : ℕ) (K : ℚ) (eligible : ℕ → Bool) (P : Finset ℕ) : Prop where
  ctx : Ctx P z
  term : Terminals P
  card : P.card ≤ k
  pos : 0≤K
  low : 2 ≤ K * ∏ p ∈ P, weight p
  high : (∏ p ∈ P, weight p)<2
  allowed : ∀p∈P, eligible p=true

def Reachable (P : Finset ℕ) (todo : List Task) := ∃ st∈todo, St P st.1 st.2

theorem block_sound {z k : ℕ} {K : ℚ} {eligible : ℕ → Bool} {P : Finset ℕ}
    (E : Evidence z k K eligible P) (ops : List Op) (src dst : List Task)
    (h : execute z k K eligible src ops=some dst) (hr : Reachable P src) : Reachable P dst := by
  induction ops generalizing src with
  | nil =>
    simp [execute] at h
    exact h ▸ hr
  | cons op ops ih =>
    obtain ⟨s,hs,hS⟩ := hr
    cases src with
    | nil => simp at hs
    | cons st todo =>
      simp only [execute,List.foldl_cons,blockStep] at h
      cases hls : successor z k K eligible op st with
      | none =>
        rw [hls,Option.map_none] at h
        have nfold (xs : List Op) : xs.foldl (blockStep z k K eligible) none=none := by
          induction xs with
          | nil => rfl
          | cons _ _ ih' => exact ih'
        rw [nfold] at h
        contradiction
      | some ls =>
        rw [hls,Option.map_some] at h
        refine ih (ls++todo) h ?_
        rcases List.mem_cons.mp hs with rfl | hs'
        · obtain ⟨u,hu,hSu⟩ := step_valid E.ctx E.term E.card E.pos E.low E.high E.allowed hS hls
          exact ⟨u,List.mem_append_left _ hu,hSu⟩
        · exact ⟨s,List.mem_append_right _ hs',hS⟩

end OMA.UnitaryForest
