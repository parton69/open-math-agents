import SummedError

namespace OMA.QuadraticInterval

open Finset Real Filter Topology

/-- Number of parameter values whose upper cofactor digit causes no carry. -/
def badUpperCount (p M a b L : ℕ) : ℕ :=
  ((range L).filter (fun z => 2 * (((b + M * (a + z)) ^ 2 / M) % p) < p)).card

private lemma largeError {p : ℕ} (hp : 0 < p) : 1 ≤ intervalError p := by
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hl := Real.log_natCast_nonneg p
  have hprod : 1 ≤ 6 * (p : ℝ) * (2 + log p) := by nlinarith
  have hs : 1 ≤ sqrt (6 * p * (2 + log p)) := by
    simpa using Real.sqrt_le_sqrt hprod
  unfold intervalError
  nlinarith

/-- Uniform two-sided local discrepancy centered at the half-density harmonic main term. -/
theorem badUpperCount_discrepancy {T : ℝ} {p M a b L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : ¬p ∣ M) (hL : L ≤ p) (hLen : |(L : ℝ) - T / p| ≤ 1) :
    |(badUpperCount p M a b L : ℝ) - T / (2 * p)| ≤ 2 * intervalError p := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (fun hz => hM (hz ▸ dvd_zero _))
  have digit (w : ℕ) : (b + M*w)^2 / M = M*w^2 + 2*b*w + b^2/M := by
    rw [show (b+M*w)^2=b^2+M*(M*w^2+2*b*w) by ring,
      Nat.add_mul_div_left _ _ hMpos, add_comm]
  have hf : badUpperCount p M a b L =
      ((range L).filter (fun z => (M*(a+z)^2+(2*b)*(a+z)+b^2/M)%p < (p+1)/2)).card := by
    unfold badUpperCount
    congr 1
    apply filter_congr; intro z _; rw [digit]; omega
  have h := quadratic_interval_discrepancy (a:=a) (B:=2*b) (C:=b^2/M)
    hp hp2 hM hL (show (p+1)/2 ≤ p by omega)
  rw [← hf] at h
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hodd := hp.odd_of_ne_two hp2
  have hhalf : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = p + 1 := by
    exact_mod_cast (show 2 * ((p+1)/2) = p+1 by obtain ⟨i, hi⟩ := hodd; omega)
  have hsplit : (L : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) / p - T / (2*p) =
      ((L : ℝ) - T/p)/2 + (L : ℝ)/(2*p) := by field_simp; nlinarith [congrArg (fun x : ℝ => (L:ℝ)*x) hhalf]
  have hLr : (L:ℝ) ≤ p := by exact_mod_cast hL
  have hratio : (L:ℝ) / (2*p) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htri := abs_add_le (((L:ℝ) - T/p)/2) ((L:ℝ)/(2*p))
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_of_nonneg (by positivity : (0:ℝ)≤L/(2*p))] at htri
  have hmain : |(L : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) / p - T / (2*p)| ≤ 1 := by
    rw [hsplit]; linarith
  have htotal := abs_sub_le (badUpperCount p M a b L : ℝ) ((L:ℝ) * (((p+1)/2:ℕ):ℝ) / p) (T/(2*p))
  change _ ≤ intervalError p at h
  linarith [largeError hp.pos]

/-- The total number of noncarrying upper digits over any choice of prime residues
in the intermediate band equals half the harmonic prime mass, with error tending to zero.
The parameter interval and residue representative can vary with both T and p. -/
theorem normalized_badUpperCount {α : ℝ} (hα : α < 2/3) (M : ℕ)
    (S : ℝ → Finset ℕ) (a b L : ℝ → ℕ → ℕ)
    (hs : ∀ T, 1 ≤ T → ∀ p ∈ S T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ M ∧ (p:ℝ) ≤ T^α ∧
      L T p ≤ p ∧ |(L T p:ℝ) - T/p| ≤ 1) :
    Tendsto (fun T : ℝ => (∑ p ∈ S T, (badUpperCount p M (a T p) (b T p) (L T p) : ℝ))/T -
        (∑ p ∈ S T, (1:ℝ)/p)/2) atTop (𝓝 0) := by
  have he := sum_interval_error_vanishes hα S (fun T hT p hp =>
    ⟨(hs T hT p hp).1.pos,(hs T hT p hp).2.2.2.1⟩)
  have he2 := he.const_mul 2
  simp only [mul_zero] at he2
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he2
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hTpos : 0<T := by linarith
  let F p : ℝ := badUpperCount p M (a T p) (b T p) (L T p)
  have hdiff : (∑ p ∈ S T, F p)/T - (∑ p ∈ S T, (1:ℝ)/p)/2 =
      (∑ p ∈ S T, (F p - T/(2*p)))/T := by
    rw [sum_sub_distrib,sub_div,Finset.sum_div,Finset.sum_div]
    congr 1; rw [Finset.sum_div]; apply sum_congr rfl; intro p hp
    have hpR : (0:ℝ)<p := by exact_mod_cast (hs T hT p hp).1.pos
    field_simp
  change |(∑ p ∈ S T, F p)/T - (∑ p ∈ S T, (1:ℝ)/p)/2| ≤ _
  rw [hdiff, abs_div, abs_of_pos hTpos, ←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hTpos.le
  calc |∑ p ∈ S T, (F p - T/(2*p))| ≤ ∑ p ∈ S T, |F p - T/(2*p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S T, 2*intervalError p := by
      apply sum_le_sum; intro p hp
      obtain ⟨hprim,h2,hM,_,hl,hlen⟩ := hs T hT p hp
      exact badUpperCount_discrepancy hprim h2 hM hl hlen
    _ = _ := (mul_sum _ _ _).symm

end OMA.QuadraticInterval

#print axioms OMA.QuadraticInterval.normalized_badUpperCount
