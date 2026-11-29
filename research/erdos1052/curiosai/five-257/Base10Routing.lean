import ColorSetup

/-! The four prefixes found by physbuzz and RGerhardt-Pressmind as one cover. -/
namespace OMA.UnitaryForest.Base10

abbrev Routed (f : ℕ→Prop) :=
  (f 607 ∧ (f 3967 ∨ f 4111)) ∨ (f 991 ∧ f 1783 ∧ f 4111 ∧ (f 7927 ∨ f 8191))

theorem routed_mono {f g : ℕ→Prop} (h : ∀ p, f p → g p) : Routed f → Routed g := by
  rintro (⟨a,b|c⟩|⟨a,b,c,d|e⟩)
  · exact Or.inl ⟨h _ a,Or.inl (h _ b)⟩
  · exact Or.inl ⟨h _ a,Or.inr (h _ c)⟩
  · exact Or.inr ⟨h _ a,h _ b,h _ c,Or.inl (h _ d)⟩
  · exact Or.inr ⟨h _ a,h _ b,h _ c,Or.inr (h _ e)⟩

theorem drop_routed {P : Finset ℕ} {xs : List ℕ} {n : ℕ} {todo : List Task}
    (denied : ¬Routed (·∈P)) (r : Routed (·∈xs)) (reach : Reachable P ((xs,n)::todo)) :
    Reachable P todo := by
  obtain ⟨s,hs,st⟩ := reach
  rcases List.mem_cons.mp hs with rfl|ht
  · exact (denied (routed_mono st.subset r)).elim
  · exact ⟨s,ht,st⟩

end OMA.UnitaryForest.Base10
