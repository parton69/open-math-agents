import LeafTail

/-! Weighted successor-forest estimates. The path charging argument adapts the finite-state
procedure of @SlipstreamAI (#40220) to an unbounded exponent at the exceptional odd prime. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_mul_pow_of_odd_primes_eq)

def weight (p : ℕ) : ℚ := 1 + 1/(p : ℚ)
def opens (X : List ℕ) : List ℕ := X.filter (fun c => X.all fun q => (q+1)%c != 0)
def score (X : List ℕ) : ℚ := (X.map weight).prod

structure Ctx (P : Finset ℕ) (z : ℕ) : Prop where
  hz : z.Prime
  big : 4 ≤ z
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  close : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  unique : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q
  square : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c*c ∣ p+1

structure St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop where
  subset : ∀ p ∈ X, p ∈ P
  nd : X.Nodup
  complete : ∀ p ∈ P, p<N → p ∈ X

theorem open_of_child {P : Finset ℕ} {z N : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) {c p : ℕ} (hcx : c ∈ X) (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z)
    (hp : p ∈ P) (hpx : p ∉ X) (hd : c ∣ p+1) : c ∈ opens X := by
  apply List.mem_filter.mpr
  refine ⟨hcx, List.all_eq_true.mpr ?_⟩
  intro q hq
  simp only [bne_iff_ne]
  exact fun h => hpx ((C.unique c hc hc2 hcz p hp q (S.subset q hq) hd
    (Nat.dvd_of_mod_eq_zero h)) ▸ hq)

theorem rem_bound {P : Finset ℕ} {z N J : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) (hN : 4 ≤ N) (hJ : 1 ≤ J) :
    ∏ p ∈ P.filter (fun p => p ∉ X), weight p ≤
      B N ^ (opens X).length * ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3))) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({z} : Finset ℕ)
  let Q := P.filter (fun p => p ∉ X)
  have inP {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).1
  have outX {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).2
  have bigQ {q : ℕ} (hq : q ∈ Q) : N ≤ q := by
    by_contra! h
    exact outX hq (S.complete _ (inP hq) h)
  have child {p : ℕ} (hp : p ∈ Q) (h1 : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2*g p ≤ p+1 := by
    obtain ⟨hc,h2,hz⟩ := (hg p).2.2.1 h1
    have hz' : g p ≠ z := fun h => hz (Finset.mem_singleton.mpr h)
    exact ⟨hc,h2,hz', C.close _ hc h2 hz' _ (inP hp) (hg p).1,
      two_mul_le hc h2 (C.primes _ (inP hp)).1 (C.primes _ (inP hp)).2 (hg p).1⟩
  have nonone {p : ℕ} (hp : g p ∈ Q) : g p ≠ 1 := (C.primes _ (inP hp)).1.ne_one
  have path := path_bound g B Q.card Q rfl
    (fun q hq => (C.primes q (inP hq)).1.pos)
    (fun q hq hgp => by have hc := child hq (nonone hgp); have := hc.1.two_le; omega)
    (fun p hp q hq hgp he => by
      obtain ⟨hc,h2,hz,-⟩ := child hp (nonone hgp)
      exact C.unique _ hc h2 hz _ (inP hp) _ (inP hq) (hg p).1 (he ▸ (hg q).1))
    (fun q hq => one_add_le_B (C.primes _ (inP hq)).1.two_le)
    (fun q hq hgp => by
      obtain ⟨hc,-,-,-,h2⟩ := child hq (nonone hgp)
      exact B_step hc.two_le h2)
  let R := Q.filter (fun q => g q ∉ Q)
  let A := R.filter (fun q => g q ≠ 1)
  let F := R.filter (fun q => ¬g q ≠ 1)
  have inQ {q : ℕ} (hq : q ∈ R) := (Finset.mem_filter.mp hq).1
  have childOpen {q : ℕ} (hq : q ∈ A) : g q ∈ opens X := by
    obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq
    have hqQ := inQ hr
    obtain ⟨hc,h2,hz,hp,-⟩ := child hqQ h1
    have hx : g q ∈ X := by
      by_contra h
      exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact open_of_child C S hx hc h2 hz (inP hqQ) (outX hqQ) (hg q).1
  have hcard : A.card ≤ (opens X).length := by
    apply (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans
      (List.toFinset_card_le _)
    · intro q hq
      exact List.mem_toFinset.mpr (childOpen hq)
    · intro p hp q hq he
      obtain ⟨hpR,h1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqR,-⟩ := Finset.mem_filter.mp hq
      obtain ⟨hc,h2,hz,-⟩ := child (inQ hpR) h1
      exact C.unique _ hc h2 hz _ (inP (inQ hpR)) _ (inP (inQ hqR)) (hg p).1 (he ▸ (hg q).1)
  have hBN : 1 ≤ B N := by
    have : (4 : ℚ) ≤ N := by exact_mod_cast hN
    rw [B,le_div_iff₀ (by linarith)]
    linarith
  have hA : ∏ q ∈ A, B q ≤ B N^(opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN hcard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq
      exact B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos
    · intro q hq
      exact B_anti (by omega) (bigQ (inQ (Finset.mem_filter.mp hq).1))
  have hF := pure_tail C.big hN hJ F (fun q hq => bigQ (inQ (Finset.mem_filter.mp hq).1)) (by
    intro q hq
    obtain ⟨hqR,h1⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=z) (M:=q+1) (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp h1) c hc hc2 hd))
    refine ⟨k,j,?_,he⟩
    by_contra! h
    have hk : k=0 := by omega
    rw [hk,pow_zero,one_mul] at he
    have hodd := (C.primes _ (inP (inQ hqR))).1.odd_of_ne_two (C.primes _ (inP (inQ hqR))).2
    have hzo := (C.hz.odd_of_ne_two (by have := C.big; omega)).pow (n:=j)
    obtain ⟨u,hu⟩ := hodd
    obtain ⟨v,hv⟩ := hzo
    omega)
  apply path.trans
  change ∏ q ∈ R, B q ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul hA hF (Finset.prod_nonneg fun q hq =>
    B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos)
    (pow_nonneg (zero_le_one.trans hBN) _)

theorem split_score {P : Finset ℕ} {X : List ℕ} {N : ℕ} (S : St P X N) :
    (∏ p ∈ P, weight p) = score X * ∏ p ∈ P.filter (fun p => p ∉ X), weight p := by
  have e : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    exact ⟨fun h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨S.subset _ (List.mem_toFinset.mp h),List.mem_toFinset.mp h⟩⟩
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X), e, List.prod_toFinset _ S.nd]
  rfl

#print axioms rem_bound
end OMA.UnitaryForest
