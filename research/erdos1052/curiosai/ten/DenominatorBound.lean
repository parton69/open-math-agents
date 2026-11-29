import SeedTen

/-! A divisor coprime to all forced bases must be absorbed by the optional components. -/
namespace OMA.ComponentSearch
open Finset

def optional (L : List ℕ) (F : Finset ℕ) := L.filter (fun x => x.minFac ∉ F)

theorem optional_bases (L : List ℕ) (F : Finset ℕ) : bases (optional L F) = bases L \ F := by
  ext p
  simp only [bases,optional,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,mem_sdiff]
  constructor
  · rintro ⟨x,⟨hx,hxF⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hxF⟩
  · rintro ⟨⟨x,hx,rfl⟩,hF⟩
    exact ⟨x,⟨hx,hF⟩,rfl⟩

theorem optional_length {L : List ℕ} {F : Finset ℕ} (hF : F ⊆ bases L)
    (hn : (L.map Nat.minFac).Nodup) : (optional L F).length = L.length-F.card := by
  have hs : (optional L F).Sublist L := List.filter_sublist
  have ho := hn.sublist (hs.map Nat.minFac)
  have h1 : (bases (optional L F)).card=(optional L F).length := by simpa [bases] using List.toFinset_card_of_nodup ho
  have h2 : (bases L).card=L.length := by simpa [bases] using List.toFinset_card_of_nodup hn
  rw [←h1,optional_bases,Finset.card_sdiff_of_subset hF,h2]

theorem optional_dvd {D : ℕ} {F : Finset ℕ} (L : List ℕ)
    (hc : D.Coprime (∏ p ∈ F,p)) (hd : D∣L.prod) (hp : ∀ x∈L,IsPrimePow x) :
    D∣(optional L F).prod := by
  let forced := L.filter (fun x => x.minFac ∈ F)
  have hf : D.Coprime forced.prod := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro x hx
    have ⟨hxL,hbase⟩ := List.mem_filter.mp hx
    have hdv : x.minFac∣∏ p ∈ F,p := Finset.dvd_prod_of_mem id (of_decide_eq_true hbase)
    have hcop := Nat.Coprime.of_dvd_right hdv hc
    obtain ⟨p,e,hp',he,rfl⟩ := (isPrimePow_nat_iff x).mp (hp x hxL)
    rw [hp'.pow_minFac he.ne'] at hcop
    exact hcop.pow_right e
  have eq : forced.prod*(optional L F).prod=L.prod := by
    simpa [forced,optional] using List.prod_map_filter_mul_prod_map_filter_not (fun x : ℕ => x.minFac ∈ F) id L
  apply hf.dvd_of_dvd_mul_left
  rwa [eq]

private theorem product_at_most (u : ℕ) (L : List ℕ) (h : ∀ x∈L,x≤u) :
    L.prod≤u^L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem exists_large_optional {k lo P Q D u : ℕ} {L used : List ℕ} {F : Finset ℕ}
    (h : Tail k lo P Q used L) (hcop : Q.Coprime P) (hF : F ⊆ bases L)
    (hc : D.Coprime (∏ p ∈ F,p)) (hd : D∣Q) (hcut : u^(k-F.card)<D) :
    ∃ x∈L, x.minFac ∉ F ∧ u<x := by
  have hQ : Q∣L.prod := hcop.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
  have hdv := optional_dvd L hc (hd.trans hQ) h.powers
  have hlen := optional_length hF (List.nodup_append.mp h.distinct).2.1
  by_contra! hn
  have hcap := product_at_most u (optional L F) (fun x hx => by
    obtain ⟨hx',hh⟩ := List.mem_filter.mp hx
    exact hn x hx' (of_decide_eq_true hh))
  have hpos : 0<(optional L F).prod := List.prod_pos fun x hx =>
    (h.powers x (List.mem_filter.mp hx).1).one_lt.trans' (by decide)
  rw [hlen,h.length_eq] at hcap
  have := Nat.le_of_dvd hpos hdv
  omega

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.exists_large_optional
