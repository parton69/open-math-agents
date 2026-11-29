import Replay
import Tight

/-! Exclude the boundary valuation a = 8 when 5 divides n. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
abbrev smallK : ℚ := (257/256)*(1+1/257^8)

def jumpBound (B : ℚ) (X : List ℕ) (U : ℕ) : Bool := decide (2≤U ∧ B≤ score X*weight (U-1))

theorem bounded_jump {B : ℚ} {P : Finset ℕ} {z N U : ℕ} (C : Ctx P z) (hi : ∏ p ∈ P, weight p < B)
    {X : List ℕ} (S : St P X N) (h : jumpBound B X U = true) : St P X U := by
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

inductive Small
  | stop
  | move (U : ℕ) (t : Small)
  | wind (U : ℕ) (F : List ℕ) (t : Small)
  | split (yes no : Small)

def verifySmall (k : ℕ) (K B : ℚ) (eligible : ℕ → Bool) : Small → List ℕ → ℕ → Bool
  | .stop,X,N => countLow k K X N
  | .move U t,X,_ => jumpBound B X U && verifySmall k K B eligible t X U
  | .wind U F t,X,N => winCertified 257 eligible X N U F && verifySmall k K B eligible t X U
  | .split a b,X,N => !decide (N∈X) && verifySmall k K B eligible a (N::X) (N+1) &&
      verifySmall k K B eligible b X (N+1)

theorem small_sound {k : ℕ} {K B : ℚ} {eligible : ℕ→Bool} {P : Finset ℕ} (C : Ctx P 257)
    (hk : P.card≤k) (hK : 0≤K) (lo : 2≤K*∏ p∈P,weight p)
    (hi : (∏ p∈P,weight p)<B) (had : ∀ p∈P,eligible p=true) :
    ∀ (t : Small) (X : List ℕ) (N : ℕ), verifySmall k K B eligible t X N = true → St P X N → False
  | .stop,_,_,h,S => count_low C S hk hK lo h
  | .move U t,X,_,h,S => by
    simp only [verifySmall,Bool.and_eq_true] at h
    exact small_sound C hk hK lo hi had t X U h.2 (bounded_jump C hi S h.1)
  | .wind U F t,X,_,h,S => by
    simp only [verifySmall,Bool.and_eq_true] at h
    exact small_sound C hk hK lo hi had t X U h.2 (window C had S (winCertified_sound h.1))
  | .split a b,X,N,h,S => by
    simp only [verifySmall,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    obtain ⟨⟨hx,ha⟩,hb⟩ := h
    by_cases hm : N∈P
    · apply small_sound C hk hK lo hi had a (N::X) (N+1) ha
      refine ⟨fun p hp => ?_,List.nodup_cons.mpr ⟨hx,S.nd⟩,fun q hq hN => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hq
        · exact hm
        · exact S.subset _ hq
      · by_cases e : q=N
        · simp [e]
        · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
    · apply small_sound C hk hK lo hi had b X (N+1) hb
      refine ⟨S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
      have : q≠N := fun he => hm (he ▸ hq)
      omega

set_option maxRecDepth 8192 in
theorem prepare_small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 8=padicValNat 2 n) (he8 : 8∣n.factorization 257) :
    Ctx (simple n 257) 257 ∧ 2≤ smallK*∏ p∈simple n 257,weight p ∧
    (∏ p∈simple n 257,weight p) < 512/257 := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have he' : 8 ≤ n.factorization 257 := Nat.le_of_dvd (by omega) he8
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 257^n.factorization 257) : c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨mem,_,un,_,_,sq,_,_⟩ := facts hp hK bal
  have C : Ctx (simple n 257) 257 := ⟨hz,by decide,hp,
    fun c hc h2 hz => mem c hc h2 (by simpa using hz),
    fun c hc h2 hz => un c hc h2 (by simpa using hz),
    fun c hc h2 hz => sq c hc h2 (by simpa using hz)⟩
  refine ⟨C,?_⟩
  let m := n.factorization 2
  let e := n.factorization 257
  have hm' : 8 = m := by simpa [m,Nat.factorization_def n Nat.prime_two] using hm
  have small : 0 < (∏ p ∈ simple n 257, (p:ℚ)) :=
    Finset.prod_pos fun p h => by exact_mod_cast (C.primes p h).1.pos
  have weight_form : (∏ p ∈ simple n 257, weight p) =
      (∏ p ∈ simple n 257, ((p:ℚ)+1)) / (∏ p ∈ simple n 257, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (C.primes p hp).1.ne_zero
    unfold weight
    field_simp
  have hq := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at hq
  change ((2:ℚ)^m+1)*(1+257^e)*(∏ p ∈ simple n 257, ((p:ℚ)+1)) =
    2^(m+1)*257^e*(∏ p ∈ simple n 257, (p:ℚ)) at hq
  have hbal : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏ p ∈ simple n 257, weight p) = 2 := by
    rw [weight_form]
    field_simp
    rw [pow_succ] at hq
    linarith only [hq]
  have hpProd : 0 < ∏ p ∈ simple n 257, weight p := Finset.prod_pos fun _ _ => by unfold weight; positivity
  have sz : 1 + 1 / (257:ℚ)^e ≤ 1 + 1 / 257^8 := by gcongr <;> norm_num
  rw [←hm'] at hbal
  norm_num only [show (1+1/(2:ℚ)^8)=257/256 by norm_num] at hbal
  refine ⟨hbal.symm.le.trans (by unfold smallK; gcongr),?_⟩
  have hgt : 1 < 1 + 1/(257:ℚ)^e := lt_add_of_pos_right 1 (by positivity)
  have h := mul_lt_mul_of_pos_right hgt hpProd
  rw [one_mul] at h
  linarith only [hbal,h]

theorem small_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hm : padicValNat 2 n=8) :
    (simple n 257).card ≤ 8 := by
  have hs257 := ((hs 257).mpr rfl).2.2
  have h257 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),
    (dvd_pow_self 257 (by decide : (2:ℕ)≠0)).trans hs257,hn.2.ne'⟩
  have hsub : insert 257 (simple n 257) ⊆ n.primeFactors.filter (fun p => p≠2) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_filter.mpr ⟨h257,by decide⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2,
        (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1⟩
  have hc := (Finset.card_le_card hsub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
  rw [Finset.card_insert_of_notMem (by simp [simple]),hm] at hc
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem eight_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) (h5 : 5∣n) : padicValNat 2 n≠8 := by
  intro h8
  obtain ⟨C,hlo,hhi⟩ := prepare_small hn hs h8.symm (eight_dvd_even hn hs he)
  have c5 : 5∈simple n 257 := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩⟩,by decide⟩
  have c3 : 3∈simple n 257 := C.close 3 (by decide) (by decide) (by decide) 5 c5 (by decide)
  let tree : Small := (.move 5 (.wind 7 [] (.split (.move 12 (.wind 13 [] (.split (.move 86 (.wind 103 [] (.split (.move 515 (.wind 823 [] (.split (.move 1371 (.wind 2741 [5, 7, 23] (.wind 4111 [] .stop))) (.wind 1279 [13] (.split (.wind 2557 [23] .stop) (.wind 2559 [23, 29] .stop)))))) (.wind 127 [] (.split (.move 266 (.wind 531 [5, 7, 11] (.wind 1039 [2, 5, 13] .stop))) (.wind 255 [] (.wind 509 [2, 5, 7, 11] .stop))))))) (.wind 19 [] (.split (.move 29 (.wind 31 [] (.split (.move 374 (.wind 433 [] (.split (.move 2742 (.wind 3463 [] (.split (.move 13159 .stop) (.wind 4111 [] (.split (.move 8231 .stop) (.wind 8191 [2] .stop)))))) (.wind 607 [7] (.split (.move 975 (.wind 991 [] (.split (.move 59306 .stop) (.wind 1213 [13] (.split (.move 4966 .stop) (.wind 2427 [5, 23, 29] .stop)))))) (.wind 991 [5] (.split (.wind 1063 [13] (.split (.move 1384 .stop) (.wind 2127 [7, 23, 29] .stop))) (.wind 1063 [13] (.split (.wind 2127 [5, 23] .stop) (.wind 2127 [5, 11, 23, 29] .stop)))))))))) (.wind 37 [] (.split (.move 129 (.wind 223 [] (.split (.move 305 (.wind 609 [5, 7] (.wind 1217 [7, 13] .stop))) (.wind 447 [2, 5] .stop)))) (.wind 75 [5] (.wind 127 [] .stop))))))) (.wind 31 [] (.split (.wind 61 [5, 17] (.split (.wind 79 [] (.split .stop .stop)) (.wind 79 [] .stop))) (.wind 63 [5, 17] .stop)))))))) (.wind 15 [] (.wind 19 [] (.split (.wind 31 [] .stop) (.wind 31 [] .stop)))))))
  apply small_sound C (small_card hn hs h8) (by norm_num [smallK]) hlo hhi (allowed C c5)
    tree [3,5] 2 (by decide +kernel)
  refine ⟨?_,by decide,fun q hq hsmall => by have := (C.primes _ hq).1.two_le; omega⟩
  simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro c3 c5

#print axioms eight_impossible
end OMA.UnitaryForest
