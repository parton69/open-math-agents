import State

/-! Explicit global component bounds for a fixed residual ratio and length. -/
namespace OMA.ComponentSearch

private theorem product_deficit (xs : List ℕ) (x : ℕ) (h : ∀ z ∈ xs, x ≤ z) :
    (x+1)*(xs.map (·+1)).prod ≤ (x+1)*xs.prod + xs.length*(xs.map (·+1)).prod := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    let A := zs.prod
    let B := (zs.map (·+1)).prod
    have hmul := Nat.mul_le_mul_left z ih'
    have hrest := Nat.mul_le_mul_right B (Nat.succ_le_succ hz)
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    change (x+1)*((z+1)*B) ≤ (x+1)*(z*A)+(zs.length+1)*((z+1)*B)
    change z*((x+1)*B) ≤ z*((x+1)*A+zs.length*B) at hmul
    nlinarith only [hmul,hrest,Nat.zero_le (zs.length*B)]

theorem smallest_le_denominator {k lo P Q x : ℕ} {used ys : List ℕ}
    (h : Tail k lo P Q used (x::ys)) (hq : 0 < Q) : x ≤ k*(Q+1) := by
  have hs := product_deficit (x::ys) x (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hh
    · rfl
    · exact ((List.pairwise_cons.mp h.ordered).1 z hh).le)
  let A := (x::ys).prod
  let B := ((x::ys).map (·+1)).prod
  have hb : 0 < B := List.prod_pos fun z hz => by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    omega
  have he : Q*B=P*A := h.balance
  rw [h.length_eq] at hs
  change (x+1)*B ≤ (x+1)*A+k*B at hs
  have hsP := Nat.mul_le_mul_left P hs
  have hsB : P*(x+1) ≤ Q*(x+1)+k*P := Nat.le_of_mul_le_mul_right
    (show (P*(x+1))*B ≤ (Q*(x+1)+k*P)*B by nlinarith only [hsP,congrArg (fun t => t*(x+1)) he]) hb
  have hlt := below_target h hq
  let d := P-Q
  have hPQ : d + Q = P := Nat.sub_add_cancel hlt.le
  have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
  have hQd := Nat.mul_le_mul_left (k*Q) hd
  apply Nat.le_of_mul_le_mul_right (c := d)
  · nlinarith only [hsB,congrArg (fun t => t*(x+1)) hPQ,congrArg (fun t => k*t) hPQ,hQd,Nat.zero_le d]
  · omega

/-- Upper bound for the largest component after k new components remain. -/
def residualCap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, R =>
    let u := (k+1)*(R+1)
    max u (residualCap k (R*(u+1)))

theorem residualCap_bound {k lo P Q R : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hq : 0 < Q) (hR : Q ≤ R) :
    ∀ y ∈ xs, y ≤ residualCap k R := by
  induction k generalizing lo P Q R used xs with
  | zero => have := List.length_eq_zero_iff.mp h.length_eq; subst xs; simp
  | succ k ih =>
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro he; have := h.length_eq; simp_all)
    have hx := (smallest_le_denominator h hq).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hR))
    have hn : Tail k (x+1) (P*x) (Q*(x+1)) (used++[x.minFac]) ys :=
      tail_step (g := 1) h (by decide) (by simp) (by simp)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hx.trans (le_max_left _ _)
    · exact (ih hn (by positivity) (Nat.mul_le_mul hR (Nat.succ_le_succ hx)) y hmem).trans (le_max_right _ _)

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.residualCap_bound
