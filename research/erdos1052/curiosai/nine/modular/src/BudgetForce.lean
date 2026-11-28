import State
import Force

namespace OMA.ComponentSearch

open Finset

/-- An upper bound for the remaining abundancy, cross-multiplied to stay in Nat.
Every required base consumes one distinct slot whose component is at least w p. -/
theorem weightedRatio {lo : ℕ} (w : ℕ → ℕ) (L : List ℕ) (F : Finset ℕ)
    (hF : F ⊆ bases L) (hn : (L.map Nat.minFac).Nodup)
    (hlo : ∀ x ∈ L, lo ≤ x) (hw : ∀ x ∈ L, x.minFac ∈ F → w x.minFac ≤ x) :
    (L.map (·+1)).prod * lo^(L.length - F.card) * (∏ p ∈ F, w p) ≤
      L.prod * (lo+1)^(L.length - F.card) * (∏ p ∈ F, (w p + 1)) := by
  induction L generalizing F with
  | nil =>
    have : F = ∅ := by simpa [bases] using hF
    simp [this]
  | cons x L ih =>
    have hn' := List.nodup_cons.mp hn
    have hlow : ∀ y ∈ L, lo ≤ y := fun y hy => hlo y (List.mem_cons_of_mem x hy)
    have hsub : F.erase x.minFac ⊆ bases L := by
      intro p hp
      obtain ⟨hpne,hpm⟩ := mem_erase.mp hp
      have hm := hF hpm
      simpa [bases,hpne] using hm
    by_cases hx : x.minFac ∈ F
    · have hs : (x+1)*w x.minFac ≤ x*(w x.minFac+1) := by nlinarith [hw x (by simp) hx]
      have hi := ih (F.erase x.minFac) hsub hn'.2 hlow
        (fun y hy hm => hw y (List.mem_cons_of_mem x hy) (mem_of_mem_erase hm))
      have hc : (x::L).length - F.card = L.length - (F.erase x.minFac).card := by
        have := card_erase_add_one hx
        simp only [List.length_cons]
        omega
      rw [hc, ← mul_prod_erase F w hx, ← mul_prod_erase F (fun p => w p + 1) hx]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul hs hi
    · have hsub' : F ⊆ bases L := by simpa [erase_eq_of_notMem hx] using hsub
      have hs : (x+1)*lo ≤ x*(lo+1) := by nlinarith [hlo x (by simp)]
      have hi := ih F hsub' hn'.2 hlow (fun y hy hm => hw y (List.mem_cons_of_mem x hy) hm)
      have hc : (x::L).length - F.card = L.length - F.card + 1 := by
        have := required_card_le hsub'
        simp only [List.length_cons]
        omega
      rw [hc, pow_succ, pow_succ]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul hs hi

theorem Tail.forced_bound {k lo P Q : ℕ} {used L : List ℕ} (h : Tail k lo P Q used L)
    (F : Finset ℕ) (w : ℕ → ℕ) (hF : F ⊆ bases L)
    (hw : ∀ x ∈ L, x.minFac ∈ F → w x.minFac ≤ x) :
    P * lo^(k - F.card) * (∏ p ∈ F, w p) ≤
      Q * (lo+1)^(k - F.card) * (∏ p ∈ F, (w p + 1)) := by
  have hi := weightedRatio w L F hF (List.nodup_append.mp h.distinct).2.1 h.floor hw
  have hm := Nat.mul_le_mul_left Q hi
  rw [← mul_assoc, ← mul_assoc, h.balance, h.length_eq] at hm
  have hpos : 0 < L.prod := List.prod_pos fun y hy => (h.powers y hy).one_lt.trans_le' (by decide)
  exact Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hm) hpos

theorem Tail.force_subset {k lo P Q : ℕ} {used L : List ℕ} (h : Tail k lo P Q used L)
    (hc : Q.Coprime P) : required Q (decide (2 ∉ used)) ⊆ bases L := by
  apply required_subset hc h.balance.symm h.powers
  intro h2
  have hu : 2 ∉ used := of_decide_eq_true h2
  simpa [bases] using (List.mem_append.mp h.two).resolve_left hu

/-- A known prime-power divisor of the entire remaining product must be absorbed by the
unique component with that prime base. -/
theorem power_dvd_component {p e x : ℕ} (hp : p.Prime) (L : List ℕ)
    (hx : x ∈ L) (hbase : x.minFac = p) (hpow : ∀ y ∈ L, IsPrimePow y)
    (hn : (L.map Nat.minFac).Nodup) (hd : p^e ∣ L.prod) : p^e ∣ x := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    have hn' := List.nodup_cons.mp hn
    have hs : ∀ z ∈ ys, IsPrimePow z := fun z hz => hpow z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.mp hx with rfl | hx
    · have hnd : ¬ p ∣ ys.prod := by
        intro hc
        exact hn'.1 (hbase ▸ List.mem_toFinset.mp (base_of_dvd_prod hp hs hc))
      exact ((hp.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_right hd
    · have hnd : ¬ p ∣ y := by
        intro hc
        have hy := base_of_dvd_component hp (hpow y (by simp)) hc
        exact hn'.1 (List.mem_map.mpr ⟨x,hx,hbase.trans hy.symm⟩)
      exact ih hx hs hn'.2 (((hp.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_left hd)

/-- Two checkable sufficient conditions for using p^e as a lower bound on its component. -/
theorem Tail.lower_power {k lo P Q p e : ℕ} {used L : List ℕ}
    (h : Tail k lo P Q used L) (hc : Q.Coprime P) (hp : p.Prime)
    (cert : p^e ∣ Q ∨ p^(e-1) < lo) {x : ℕ} (hx : x ∈ L) (hb : x.minFac = p) :
    p^e ≤ x := by
  have hxp := h.powers x hx
  rcases cert with hd | hs
  · have hprod : Q ∣ L.prod := hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
    exact Nat.le_of_dvd (by have := hxp.one_lt; omega)
      (power_dvd_component hp L hx hb h.powers (List.nodup_append.mp h.distinct).2.1 (hd.trans hprod))
  · obtain ⟨q,j,hq,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hxp
    rw [hq.pow_minFac hj.ne'] at hb
    subst q
    have hv := h.floor _ hx
    apply Nat.pow_le_pow_right hp.pos
    by_contra! hh
    have := Nat.pow_le_pow_right hp.pos (show j ≤ e-1 by omega)
    omega

end OMA.ComponentSearch
