import Mathlib

/-! Bounded generators for candidate prime powers and integers supported on a given list. -/
namespace OMA.UnitarySearch

/-- Powers of p in [lo,hi], including its zeroth power where applicable. -/
def powers (p lo hi : ℕ) : List ℕ :=
  ((List.range (Nat.log p hi + 1)).map (p ^ ·)).filter (lo ≤ ·)

theorem powers_complete {p lo hi e : ℕ} (hp : 1 < p) (hl : lo ≤ p^e) (hu : p^e ≤ hi) :
    p^e ∈ powers p lo hi := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨e, List.mem_range.mpr ?_, rfl⟩, by simpa⟩
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hu)

def smooth : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (powers p 1 hi).flatMap fun u =>
      (smooth ps (hi / u)).map (u * ·)

/-- Every positive integer with the given prime support and size occurs in the list.
The list can contain extraneous candidates if F includes composite numbers. -/
theorem smooth_complete {F : List ℕ} {x hi : ℕ} (hx : 0 < x) (hu : x ≤ hi)
    (hs : ∀ p, p.Prime → p ∣ x → p ∈ F) : x ∈ smooth F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smooth,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans (Nat.ordCompl_dvd x p))) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ powers p 1 hi := by
        by_cases hp : p.Prime
        · exact powers_complete hp.one_lt hu1 hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          simp [powers,u,he]
          exact ⟨0, Nat.zero_le _, Or.inr rfl⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup,huv⟩⟩
      exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)

/-- Enumerate p-powers up to both an absolute size limit and an exponent limit. -/
def cappedPowers (p hi cap : ℕ) : List ℕ :=
  (List.range (min cap (Nat.log p hi) + 1)).map (p ^ ·)

theorem cappedPowers_complete {p hi cap e : ℕ} (hp : 1 < p)
    (he : e ≤ cap) (hu : p^e ≤ hi) : p^e ∈ cappedPowers p hi cap := by
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le
    (le_min he (Nat.le_log_of_pow_le hp hu))),rfl⟩

def smoothCapped (cap : ℕ → ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (cappedPowers p hi (cap p)).flatMap fun u =>
      (smoothCapped cap ps (hi / u)).map (u * ·)

theorem smoothCapped_complete {F : List ℕ} {cap : ℕ → ℕ} {x hi : ℕ}
    (hx : 0 < x) (hu : x ≤ hi) (hs : ∀ p, p.Prime → p ∣ x → p ∈ F)
    (hc : ∀ p ∈ F, x.factorization p ≤ cap p) : x ∈ smoothCapped cap F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smoothCapped,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hvx : v ∣ x := Nat.ordCompl_dvd x p
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans hvx)) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ cappedPowers p hi (cap p) := by
        by_cases hp : p.Prime
        · exact cappedPowers_complete hp.one_lt (hc p (by simp)) hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega),by simp [u,he]⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup ?_,huv⟩⟩
      · exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)
      · intro r hr
        exact ((Nat.factorization_le_iff_dvd hv.ne' hx.ne').mpr hvx r).trans
          (hc r (List.mem_cons_of_mem p hr))

end OMA.UnitarySearch
