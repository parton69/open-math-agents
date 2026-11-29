import Forest
import Generators

/-! A finite certificate for successor-chain exclusions. Computational checks are kernel reductions. -/
namespace OMA.UnitaryForest
open OMA.UnitarySearch (smoothCapped smoothCapped_complete)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def winOk (z : ℕ) (admit : ℕ → Bool) (X : List ℕ) (N U : ℕ) : Bool :=
  decide (U < 2*N) && (smoothCapped (fun p => if p=2 ∨ p=z then Nat.log 2 U else 1)
    (2::z::opens X) U).all (fun d =>
      let p := d-1
      p<N || U≤p || p ∈ X || !admit p || p.minFac != p)

theorem window {z N U : ℕ} {P : Finset ℕ} (C : Ctx P z) {admit : ℕ → Bool}
    (had : ∀ p ∈ P, admit p = true) {X : List ℕ} (S : St P X N)
    (h : winOk z admit X N U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hU,h⟩ := h
  have support {c : ℕ} (hc : c.Prime) (hd : c ∣ p+1) :
      c ∈ 2::z::opens X := by
    by_cases hc2 : c=2
    · simp [hc2]
    by_cases hcz : c=z
    · simp [hcz]
    have hcp := C.close c hc hc2 hcz p hp hd
    have hd2 := two_mul_le hc hc2 (C.primes p hp).1 (C.primes p hp).2 hd
    have hcx := S.complete _ hcp (by omega)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (open_of_child C S hcx hc hc2 hcz hp hx hd))
  have he : ∀ c ∈ 2::z::opens X, (p+1).factorization c ≤
      if c=2 ∨ c=z then Nat.log 2 U else 1 := by
    intro c _
    split_ifs with hs
    · have hcp : c.Prime := by rcases hs with rfl | rfl <;> first | exact Nat.prime_two | exact C.hz
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left hcp.two_le _).trans
        ((Nat.ordProj_le c (by omega : p+1 ≠ 0)).trans (by omega))
    · by_cases hcp : c.Prime
      · by_contra! hbad
        have h2 := (hcp.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr
          (by omega : 2 ≤ (p+1).factorization c)
        exact C.square c hcp (fun e => hs (Or.inl e)) (fun e => hs (Or.inr e)) _ hp
          (by simpa [pow_two] using h2)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hcp]
  have check := h (p+1) (smoothCapped_complete (by omega) (by omega) (fun _ => support) he)
  have hn : ¬p<N := fun h => hx (S.complete p hp h)
  simpa [hn, Nat.not_le_of_lt hpU, hx, had p hp, (C.primes p hp).1.minFac_eq] using check

def lowOk (z : ℕ) (K : ℚ) (X : List ℕ) (N J : ℕ) : Bool :=
  decide (4 ≤ N ∧ 1 ≤ J ∧ K * score X * (B N ^ (opens X).length *
    ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3)))) < 2)

theorem low {z N J : ℕ} {P : Finset ℕ} (C : Ctx P z) {K : ℚ} (hK : 0 ≤ K)
    (hlo : 2 ≤ K * ∏ p ∈ P, weight p) {X : List ℕ} (S : St P X N)
    (h : lowOk z K X N J = true) : False := by
  obtain ⟨hN,hJ,ht⟩ := of_decide_eq_true h
  rw [split_score S, ← mul_assoc] at hlo
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro p hp
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hp
    unfold weight
    positivity
  exact (not_lt_of_ge (hlo.trans (mul_le_mul_of_nonneg_left (rem_bound C S hN hJ)
    (mul_nonneg hK hs)))) ht

def jumpOk (X : List ℕ) (U : ℕ) : Bool := decide (2 ≤ U ∧ 2 ≤ score X * weight (U-1))

theorem jump {P : Finset ℕ} {z N U : ℕ} (C : Ctx P z) (hi : ∏ p ∈ P, weight p < 2)
    {X : List ℕ} (S : St P X N) (h : jumpOk X U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  obtain ⟨hU,hj⟩ := of_decide_eq_true h
  have hpos : (0 : ℚ) < p := by exact_mod_cast (C.primes p hp).1.pos
  have hle : (p : ℚ) ≤ (U-1 : ℕ) := by exact_mod_cast (by omega : p ≤ U-1)
  have hwp : weight (U-1) ≤ weight p := by
    unfold weight
    gcongr
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hv
    unfold weight
    positivity
  have hsub : insert p X.toFinset ⊆ P :=
    Finset.insert_subset hp (fun q hq => S.subset q (List.mem_toFinset.mp hq))
  have hball : (∏ q ∈ insert p X.toFinset, weight q) ≤ ∏ q ∈ P, weight q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => by unfold weight; positivity)
      (fun i _ _ => by unfold weight; exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_insert (fun h => hx (List.mem_toFinset.mp h)), List.prod_toFinset _ S.nd,mul_comm] at hball
  exact (not_lt_of_ge ((hj.trans (mul_le_mul_of_nonneg_left hwp hs)).trans hball)) hi

inductive Tree
  | low (exponent : ℕ)
  | jump (threshold : ℕ) (t : Tree)
  | wind (threshold : ℕ) (t : Tree)
  | branch (yes no : Tree)

def check (z : ℕ) (K : ℚ) (admit : ℕ → Bool) : Tree → List ℕ → ℕ → Bool
  | .low J, X, N => lowOk z K X N J
  | .jump U t, X, _ => jumpOk X U && check z K admit t X U
  | .wind U t, X, N => winOk z admit X N U && check z K admit t X U
  | .branch a b, X, N => !decide (N ∈ X) && check z K admit a (N::X) (N+1) && check z K admit b X (N+1)

theorem sound {z : ℕ} {P : Finset ℕ} (C : Ctx P z) {K : ℚ} (hK : 0 ≤ K)
    (hlo : 2 ≤ K * ∏ p ∈ P, weight p) (hi : ∏ p ∈ P, weight p < 2)
    {admit : ℕ → Bool} (had : ∀ p ∈ P, admit p = true) :
    ∀ (t : Tree) (X : List ℕ) (N : ℕ), check z K admit t X N = true → St P X N → False
  | .low _,_,_,h,S => low C hK hlo S h
  | .jump U t,X,_,h,S => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    exact sound C hK hlo hi had t X U h2 (jump C hi S h1)
  | .wind U t,X,_,h,S => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    exact sound C hK hlo hi had t X U h2 (window C had S h1)
  | .branch a b,X,N,h,S => by
    simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    obtain ⟨⟨hx,ha⟩,hb⟩ := h
    by_cases hm : N∈P
    · apply sound C hK hlo hi had a (N::X) (N+1) ha
      refine ⟨fun p hp => ?_,List.nodup_cons.mpr ⟨hx,S.nd⟩, fun q hq hN => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hq
        · exact hm
        · exact S.subset _ hq
      · by_cases e : q=N
        · simp [e]
        · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
    · apply sound C hK hlo hi had b X (N+1) hb
      refine ⟨S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
      have : q≠N := fun h => hm (h ▸ hq)
      omega

#print axioms sound
end OMA.UnitaryForest
