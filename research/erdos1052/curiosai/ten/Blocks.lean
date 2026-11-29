import Force
import State

/-! Pairwise coprime divisors consume distinct prime-power components, even when their primality is unknown. -/
namespace OMA.ComponentSearch

theorem block_bases_nodup {ds : List ℕ} (hlarge : ∀ d ∈ ds, 1<d)
    (hco : ds.Pairwise Nat.Coprime) : (ds.map Nat.minFac).Nodup := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hleft,hrest⟩ := List.pairwise_cons.mp hco
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun u hu => hlarge u (List.mem_cons_of_mem _ hu)) hrest⟩
    intro hm
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    have h1 := Nat.eq_one_of_dvd_coprimes (hleft u hu) (Nat.minFac_dvd d)
      (show d.minFac ∣ u from he ▸ Nat.minFac_dvd u)
    exact (Nat.minFac_prime (ne_of_gt (hlarge d List.mem_cons_self))).ne_one h1

theorem block_bases_in_tail {k lo P Q : ℕ} {used xs ds : List ℕ} (h : Tail k lo P Q used xs)
    (hc : Q.Coprime P) (hdiv : ∀ d ∈ ds, 1<d ∧ d ∣ Q) :
    (ds.map Nat.minFac).toFinset ⊆ bases xs := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  have ⟨hl,hQ⟩ := hdiv d hd
  have hdvd : Q ∣ xs.prod := hc.dvd_of_dvd_mul_left (h.balance ▸ dvd_mul_right Q _)
  exact base_of_dvd_prod (Nat.minFac_prime (ne_of_gt hl)) h.powers
    ((Nat.minFac_dvd d).trans (hQ.trans hdvd))

theorem blocks_count_le {k lo P Q : ℕ} {used xs ds : List ℕ} (h : Tail k lo P Q used xs)
    (hc : Q.Coprime P) (hdiv : ∀ d ∈ ds, 1<d ∧ d ∣ Q)
    (hco : ds.Pairwise Nat.Coprime) : ds.length ≤ k := by
  have hn := block_bases_nodup (fun d hd => (hdiv d hd).1) hco
  have he := required_card_le (block_bases_in_tail h hc hdiv)
  simpa only [List.toFinset_card_of_nodup hn,List.length_map,h.length_eq] using he

theorem optional_successor_support {k lo P Q x : ℕ} {used ys ds : List ℕ}
    (h : Tail k lo P Q used (x::ys)) (hc : Q.Coprime P) (hP : P ≠ 0)
    (hdiv : ∀ d ∈ ds, 1<d ∧ d ∣ Q) (hco : ds.Pairwise Nat.Coprime)
    (hslots : k ≤ ds.length+1) (hx : x.Coprime ds.prod) :
    ∀ r, r.Prime → r ∣ x+1 → r ∣ P*ds.prod := by
  have hb := block_bases_in_tail h hc hdiv
  have hn := block_bases_nodup (fun d hd => (hdiv d hd).1) hco
  have hcard : ys.length ≤ (ds.map Nat.minFac).toFinset.card := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
    have hh := h.length_eq; simp at hh; omega
  rcases forced_or_smooth h.balance.symm (fun y hy => h.powers y (List.mem_cons_of_mem _ hy))
    hP hb hcard with hbase|⟨hs,_⟩
  · obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hbase)
    have hdvd := (Nat.minFac_dvd d).trans (List.dvd_prod hd)
    rw [he] at hdvd
    have h1 := Nat.eq_one_of_dvd_coprimes hx (Nat.minFac_dvd x) hdvd
    exact False.elim ((Nat.minFac_prime (ne_of_gt (h.powers x List.mem_cons_self).one_lt)).ne_one h1)
  · intro r hr hd
    rcases Finset.mem_union.mp (hs r hr hd) with hp|hb
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _
    · obtain ⟨d,hdmem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact dvd_mul_of_dvd_right ((Nat.minFac_dvd d).trans (List.dvd_prod hdmem)) _

end OMA.ComponentSearch
#print axioms OMA.ComponentSearch.optional_successor_support
