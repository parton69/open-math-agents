import Boundary
import Blocks

/-! Kernel-certified interval searches for a monochromatic prime-successor forest. -/
namespace OMA.UnitaryForest

structure ColorEvidence (P : Finset ℕ) (L H : ℚ) : Prop where
  C : Ctx P 257
  lower : L≤∏q∈P,weight q
  upper : (∏q∈P,weight q)<H
  positive : 0<L
  allowed : ∀ q∈P,(decide (q≤5) || decide (q%3=1))=true

theorem score_below {P : Finset ℕ} {X : List ℕ} {N : ℕ} (S : St P X N) :
    score X≤∏ q∈P,weight q := by
  have hsub : X.toFinset⊆P := fun p hp => S.subset _ (List.mem_toFinset.mp hp)
  have h := Finset.prod_le_prod_of_subset_of_one_le (f:=weight) hsub
    (fun _ _ => by unfold weight; positivity) (fun _ _ _ => by unfold weight; exact le_add_of_nonneg_right (by positivity))
  simpa only [List.prod_toFinset _ S.nd,score] using h

inductive ColOp
  | excess
  | low (j : ℕ)
  | move (u : ℕ)
  | wind (u : ℕ) (fac : List ℕ)
  | split

def colNext (L H : ℚ) (op : ColOp) (st : Task) : Option (List Task) :=
  let (xs,n) := st
  match op with
  | .excess => if H≤ score xs then some [] else none
  | .low j => if lowOk 257 (2/L) xs n j then some [] else none
  | .move u => if jumpBound H xs u then some [(xs,u)] else none
  | .wind u f => if winCertified 257 (fun p => p≤5 || p%3=1) xs n u f then some [(xs,u)] else none
  | .split => if n∉xs then some [(n::xs,n+1),(xs,n+1)] else none

theorem colStep_sound {L H : ℚ} {P : Finset ℕ} (E : ColorEvidence P L H)
    {st : Task} (S : St P st.1 st.2) {op : ColOp} {ls : List Task}
    (h : colNext L H op st=some ls) : ∃ u∈ls,St P u.1 u.2 := by
  obtain ⟨xs,n⟩ := st
  cases op with
  | excess =>
    simp only [colNext] at h
    split at h
    · rename_i hx
      exact (not_lt_of_ge (hx.trans (score_below S)) E.upper).elim
    · contradiction
  | low j =>
    simp only [colNext] at h
    split at h
    · rename_i hx
      apply False.elim
      apply low E.C (div_nonneg (by norm_num) E.positive.le) _ S hx
      calc (2:ℚ) = 2/L*L := by field_simp [E.positive.ne']
           _ ≤ _ := mul_le_mul_of_nonneg_left E.lower (div_nonneg (by norm_num) E.positive.le)
    · contradiction
  | move u =>
    simp only [colNext] at h
    split at h
    · rename_i hx
      cases h
      exact ⟨(xs,u),by simp,bounded_jump E.C E.upper S hx⟩
    · contradiction
  | wind u f =>
    simp only [colNext] at h
    split at h
    · rename_i hx
      cases h
      exact ⟨(xs,u),by simp,window E.C E.allowed S (winCertified_sound hx)⟩
    · contradiction
  | split =>
    simp only [colNext] at h
    split at h
    · rename_i hnx
      cases h
      by_cases hm : n∈P
      · refine ⟨(n::xs,n+1),by simp,fun p hp => ?_,List.nodup_cons.mpr ⟨hnx,S.nd⟩,fun q hq hN => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hq
          · exact hm
          · exact S.subset _ hq
        · by_cases e : q=n
          · simp [e]
          · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
      · refine ⟨(xs,n+1),by simp,S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
        have : q≠n := fun he => hm (he ▸ hq)
        omega
    · contradiction

def colBlockStep (L H : ℚ) (pending : Option (List Task)) (op : ColOp) : Option (List Task) :=
  match pending with
  | some (st::todo) => (colNext L H op st).map (·++todo)
  | _ => none

def colExec (L H : ℚ) (src : List Task) (ops : List ColOp) :=
  ops.foldl (colBlockStep L H) (some src)

theorem colBlock_sound {L H : ℚ} {P : Finset ℕ} (E : ColorEvidence P L H)
    (ops : List ColOp) (src dst : List Task) (h : colExec L H src ops=some dst)
    (hr : Reachable P src) : Reachable P dst := by
  induction ops generalizing src with
  | nil => simp [colExec] at h; exact h ▸ hr
  | cons op ops ih =>
    obtain ⟨s,hs,hS⟩ := hr
    cases src with
    | nil => simp at hs
    | cons st todo =>
      simp only [colExec,List.foldl_cons,colBlockStep] at h
      cases hls : colNext L H op st with
      | none =>
        rw [hls,Option.map_none] at h
        have nfold (xs : List ColOp) : xs.foldl (colBlockStep L H) none=none := by
          induction xs with
          | nil => rfl
          | cons _ _ ih' => exact ih'
        rw [nfold] at h
        contradiction
      | some ls =>
        rw [hls,Option.map_some] at h
        refine ih (ls++todo) h ?_
        rcases List.mem_cons.mp hs with rfl | hs'
        · obtain ⟨u,hu,hSu⟩ := colStep_sound E hS hls
          exact ⟨u,List.mem_append_left _ hu,hSu⟩
        · exact ⟨s,List.mem_append_right _ hs',hS⟩

#print axioms colBlock_sound
end OMA.UnitaryForest
