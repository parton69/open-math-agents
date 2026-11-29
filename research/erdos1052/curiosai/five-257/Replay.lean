import CountRules

/-! A replayable certificate for finite searches with a bounded number of components. -/
namespace OMA.UnitaryForest

def winCertified (z : ℕ) (eligible : ℕ → Bool) (X : List ℕ) (N U : ℕ) (witnesses : List ℕ) : Bool :=
  decide (U < 2*N) && (OMA.UnitarySearch.smoothCapped
    (fun p => if p=2 ∨ p=z then Nat.log 2 U else 1) (2::z::opens X) U).all (fun d =>
      let p := d-1
      p<N || U≤p || p∈X || !eligible p ||
        witnesses.any (fun f => 1<f && f<p && p%f==0))

theorem winCertified_sound {z N U : ℕ} {eligible : ℕ → Bool} {X F : List ℕ}
    (h : winCertified z eligible X N U F=true) : winOk z eligible X N U=true := by
  simp only [winCertified,Bool.and_eq_true,List.all_eq_true] at h
  simp only [winOk,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro d hd
  have hh := h.2 d hd
  simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hh ⊢
  rcases hh with h | ⟨f,_,⟨hf,hle⟩,hmod⟩
  · exact Or.inl h
  · exact Or.inr (ne_of_lt ((Nat.minFac_le_of_dvd hf (Nat.dvd_of_mod_eq_zero hmod)).trans_lt hle))

inductive Op
  | stop
  | terminal
  | forest (J : ℕ)
  | wind (U : ℕ) (witnesses : List ℕ)
  | move (U : ℕ)
  | split

abbrev Task := List ℕ × ℕ

def successor (z k : ℕ) (K : ℚ) (eligible : ℕ → Bool) (op : Op) (st : Task) : Option (List Task) :=
  let (X,N) := st
  match op with
  | .stop => if countLow k K X N then some [] else none
  | .terminal => if k-X.length+(openTops X).length<2 then some [] else none
  | .forest j => if lowOk z K X N j then some [] else none
  | .wind U f => if winCertified z eligible X N U f then some [(X,U)] else none
  | .move U => if jumpOk X U then some [(X,U)] else none
  | .split => if N∉X then some [(N::X,N+1),(X,N+1)] else none

theorem step_valid {z k : ℕ} {K : ℚ} {eligible : ℕ → Bool} {P : Finset ℕ}
    (C : Ctx P z) (T : Terminals P) (hk : P.card≤k) (hK : 0≤K)
    (lo : 2≤K*∏ p∈P,weight p) (hi : (∏ p∈P,weight p)<2) (had : ∀p∈P,eligible p=true)
    {st : Task} (S : St P st.1 st.2) {op : Op} {ls : List Task}
    (h : successor z k K eligible op st=some ls) : ∃ u∈ls, St P u.1 u.2 := by
  obtain ⟨X,N⟩ := st
  cases op with
  | stop =>
    simp only [successor] at h
    split at h
    · rename_i h'
      exact (count_low C S hk hK lo h').elim
    · contradiction
  | terminal =>
    simp only [successor] at h
    split at h
    · have htt : 2 ≤ k-X.length+(openTops X).length := terminal_count S T hk
      omega
    · contradiction
  | forest J =>
    simp only [successor] at h
    split at h
    · rename_i h'
      exact (low C hK lo S h').elim
    · contradiction
  | wind U f =>
    simp only [successor] at h
    split at h
    · rename_i h'
      cases h
      exact ⟨(X,U),by simp,window C had S (winCertified_sound h')⟩
    · contradiction
  | move U =>
    simp only [successor] at h
    split at h
    · rename_i h'
      cases h
      exact ⟨(X,U),by simp,jump C hi S h'⟩
    · contradiction
  | split =>
    simp only [successor] at h
    split at h
    · rename_i hnx
      cases h
      by_cases hm : N∈P
      · refine ⟨(N::X,N+1),by simp,fun p hp => ?_, List.nodup_cons.mpr ⟨hnx,S.nd⟩,fun q hq hN => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hq
          · exact hm
          · exact S.subset _ hq
        · by_cases e : q=N
          · simp [e]
          · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
      · refine ⟨(X,N+1),by simp,S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
        have : q≠N := fun he => hm (he ▸ hq)
        omega
    · contradiction

def play (z k : ℕ) (K : ℚ) (eligible : ℕ → Bool) : List Op → List Task → Bool
  | [],todo => todo.isEmpty
  | _::_, [] => false
  | op::ops,st::todo => match successor z k K eligible op st with
    | none => false
    | some ls => play z k K eligible ops (ls++todo)

theorem play_sound {z k : ℕ} {K : ℚ} {eligible : ℕ → Bool} {P : Finset ℕ}
    (C : Ctx P z) (T : Terminals P) (hk : P.card≤k) (hK : 0≤K)
    (lo : 2≤K*∏ p∈P,weight p) (hi : (∏ p∈P,weight p)<2) (had : ∀p∈P,eligible p=true) :
    ∀ ops todo, play z k K eligible ops todo=true → ∀ st∈todo, ¬ St P st.1 st.2
  | [],todo,h,st,hm,_ => by
    cases todo <;> simp_all [play]
  | _::_,[],_,_,h,_ => by simp at h
  | op::ops,st::todo,h,s,hs,S => by
    simp only [play] at h
    split at h
    · contradiction
    · rename_i ls hls
      have ih := play_sound C T hk hK lo hi had ops (ls++todo) h
      rcases List.mem_cons.mp hs with rfl | hi'
      · obtain ⟨u,hu,hS⟩ := step_valid C T hk hK lo hi had S hls
        exact ih u (List.mem_append_left _ hu) hS
      · exact ih _ (List.mem_append_right _ hi') S

#print axioms play_sound
end OMA.UnitaryForest
