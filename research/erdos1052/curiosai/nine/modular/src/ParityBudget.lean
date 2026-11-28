import State

/-! Powers of two consumed by the successor of each remaining odd component. -/
namespace OMA.ComponentSearch

theorem odd_product {xs : List ℕ} (ho : ∀ x ∈ xs, ¬ 2 ∣ x) : ¬ 2 ∣ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons,Nat.prime_two.dvd_mul]
    exact fun hh => hh.elim (ho x (by simp)) (ih (fun y hy => ho y (by simp [hy])))

theorem successor_budget {xs : List ℕ} (ho : ∀ x ∈ xs, ¬ 2 ∣ x) :
    2^xs.length ∣ (xs.map (·+1)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hhx := ho x (by simp)
    have hd : 2 ∣ x+1 := by omega
    simpa only [List.length_cons,pow_succ',List.map_cons,List.prod_cons] using
      Nat.mul_dvd_mul hd (ih fun y hy => ho y (by simp [hy]))

theorem tail_budget_valuation {k lo P Q : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P ≠ 0) (hq : Q ≠ 0) :
    padicValNat 2 Q + padicValNat 2 (xs.map (·+1)).prod =
      padicValNat 2 P + padicValNat 2 xs.prod := by
  have hxp : 0 < xs.prod := List.prod_pos fun x hx => (h.powers x hx).one_lt.trans' (by decide)
  have hsp : 0 < (xs.map (·+1)).prod := List.prod_pos <| by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    omega
  simpa only [padicValNat.mul hq hsp.ne',padicValNat.mul hp hxp.ne'] using
    congrArg (padicValNat 2) h.balance

theorem two_already_used {k lo P Q : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hused : 2 ∈ used) : 2^k ∣ P := by
  have oddList (x : ℕ) (hx : x ∈ xs) (he : 2 ∣ x) : False := by
    have hmin := (Nat.minFac_eq_two_iff x).mpr he
    exact (List.nodup_append.mp h.distinct).2.2 2 hused 2
      (List.mem_map.mpr ⟨x,hx,hmin⟩) rfl
  have hz : (2^k).Coprime xs.prod :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (odd_product oddList)).pow_left k
  refine hz.dvd_of_dvd_mul_right ?_
  rw [← h.balance,← h.length_eq]
  exact dvd_mul_of_dvd_right (successor_budget oddList) _

theorem remaining_two_budget {k lo P Q z : ℕ} {used xs : List ℕ}
    (h : Tail k lo P Q used xs) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hz : z ∈ xs) (hmin : z.minFac = 2) :
    k-1 + padicValNat 2 Q ≤ padicValNat 2 P + padicValNat 2 z := by
  have hd := (List.nodup_append.mp h.distinct).2.1
  have hodd (x : ℕ) (hx : x ∈ xs.erase z) (he : 2 ∣ x) : False := by
    have h1 := (Nat.minFac_eq_two_iff x).mpr he
    have h2 := List.inj_on_of_nodup_map hd (List.mem_of_mem_erase hx) hz (h1.trans hmin.symm)
    exact (List.Nodup.of_map _ hd).not_mem_erase (h2 ▸ hx)
  have hvs : 0 < (xs.map (·+1)).prod := List.prod_pos <| by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    omega
  have hbudget := successor_budget hodd
  have hsrc : 2^(k-1) ∣ (xs.map (·+1)).prod := by
    rw [List.length_erase_of_mem hz,h.length_eq] at hbudget
    rw [← List.prod_map_erase (·+1) hz]
    exact dvd_mul_of_dvd_right hbudget _
  have hzn := ((h.powers z hz).one_lt.trans' (by decide : 0<1)).ne'
  have hvz := padicValNat.eq_zero_of_not_dvd (odd_product hodd)
  have hposr : 0 < (xs.erase z).prod := List.prod_pos fun x hx =>
    ((h.powers x (List.mem_of_mem_erase hx)).one_lt.trans' (by decide))
  have hval := tail_budget_valuation h hp hq
  rw [← List.prod_erase hz,padicValNat.mul hzn hposr.ne',hvz,add_zero] at hval
  have := (padicValNat_dvd_iff_le hvs.ne').mp hsrc
  omega

end OMA.ComponentSearch
