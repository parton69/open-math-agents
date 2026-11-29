import PageCertificate

/-! Certificates for consecutive blocks of candidate components, including interior nodes. -/
namespace OMA.ComponentSearch

def ChildRange (v : StrongNode) (k lo hi : ℕ) := ∀x,lo≤x → x<hi → v.childOkay k x=true

theorem childRange_all {v k lo hi} (h : (List.range' lo (hi-lo)).all (StrongNode.childOkay v k)=true) :
    ChildRange v k lo hi := by
  intro x hx hy
  exact List.all_eq_true.mp h x (List.mem_range'_1.mpr ⟨hx,by omega⟩)

theorem childRange_join {v k lo mid hi} (h : ChildRange v k lo mid) (g : ChildRange v k mid hi) :
    ChildRange v k lo hi := by
  intro x hx hy
  by_cases hm : x < mid
  · exact h x hx hm
  · exact g x (by omega) hy

theorem verified_interval {v : StrongNode} {k lo hi : ℕ}
    (ho : v.options (k+1)=some (List.range' lo (hi-lo)))
    (hr : ChildRange v k lo hi) : v.verified (k+1)=true := by
  apply strongNode_pages ho
  intro x hx
  obtain ⟨hl,hu⟩:=List.mem_range'_1.mp hx
  exact hr x hl (by omega)

theorem child_from_verified {v : StrongNode} {k x : ℕ} (h : (v.advance x).verified k=true) :
    v.childOkay k x=true := by
  unfold StrongNode.childOkay
  split
  · exact h
  · rfl

end OMA.ComponentSearch
