import Prefix

/-! Soundness of a prefix classification with a marked even component. -/
namespace OMA.ComponentSearch

def PrefixState.tracks (s : PrefixState) (minTwo k : ℕ) (xs : List ℕ) : Prop :=
  Tracks minTwo k s.lo s.num s.den s.used s.hints xs

theorem child_tracks {s : PrefixState} {m k x : ℕ} {ys vals : List ℕ}
    (h : s.tracks m (k+1) (x::ys)) (hw : s.children m (k+1) = some vals) :
    x ∈ vals ∧ (s.child x).tracks m k ys := by
  obtain ⟨hm, ht⟩ := tracks_child_of_frontier h hw
  refine ⟨hm,?_⟩
  exact tracks_of_child_state rfl ht

-- A direct boolean tree check retains the original marked element all the way to the cut.
def verifiesCut (m rest : ℕ) (ok : PrefixState → Bool) : ℕ → PrefixState → Bool
  | 0, s => ok s || decide (s.children m rest = some [])
  | d+1, s => match s.children m (rest+d+1) with
    | none => false
    | some opts => opts.all (fun x => decide (x < m) && verifiesCut m rest ok d (s.child x))

theorem cut_sound {m rest z : ℕ} {ok : PrefixState → Bool} (hrest : 0<rest) (hzlow : m≤z)
    (d : ℕ) (s : PrefixState) (xs : List ℕ) (ht : s.tracks m (rest+d) xs)
    (hz : z∈xs) (hcheck : verifiesCut m rest ok d s = true) :
    ∃ s' ys, ok s' = true ∧ s'.tracks m rest ys ∧ z∈ys := by
  induction d generalizing s xs with
  | zero =>
    simp only [verifiesCut,Bool.or_eq_true,decide_eq_true_eq] at hcheck
    rcases hcheck with hn|hempty
    · exact ⟨s,xs,hn,ht,hz⟩
    · obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] from fun h => by simp [h] at hz)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrest)
      have hv := (child_tracks ht hempty).1
      simp at hv
  | succ d ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] from fun h => by simp [h] at hz)
    cases he : s.children m (rest+d+1) with
    | none => simp [verifiesCut,he] at hcheck
    | some vals =>
      have ⟨hm,ht'⟩ := child_tracks ht he
      have hb : vals.all (fun x => decide (x < m) && verifiesCut m rest ok d (s.child x)) = true := by
        simpa [verifiesCut,he] using hcheck
      have hg := List.all_eq_true.mp hb x hm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
      have hy : z∈ys := by rcases List.mem_cons.mp hz with h|h <;> first | exact h | omega
      exact ih (s.child x) ys ht' hy hg.2

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.cut_sound
