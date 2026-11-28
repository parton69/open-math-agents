import Erdos727.Analytic.Inversion

/-! A uniform finite estimate for the extra-digit test in the intermediate prime range
of Erdős 396. Uses Johan Land's quadratic Weyl inequality and finite Fourier
inversion from his Erdős 727 development (2c0f2bbbbba46f82011a232233bd0c852c197439).
The underlying phase may have any nonzero quadratic coefficient modulo the prime.
-/

namespace OMA.QuadraticInterval
open Erdos727 Finset Real

/-- Fourier `l¹` of an interval of ordinary residues. -/
private theorem interval_l1 {p m : ℕ} (hp : 0<p) (hm : m≤p) :
    ∑ h ∈ range p, ‖fourier p (range m) h‖ ≤ 2*p*(2+log p) := by
  calc ∑ h ∈ range p, ‖fourier p (range m) h‖
      ≤ ∑ h ∈ range p, geomBound m ((h:ℝ)/p + 0) := by
        apply sum_le_sum; intro h _
        have hterm : fourier p (range m) h = ∑ z ∈ range m, e ((-((h:ℝ)/p))*z+0) := by
          unfold Erdos727.fourier
          apply sum_congr rfl; intro z _; congr 1; ring
        rw [hterm,add_zero,← geomBound_neg m ((h:ℝ)/p)]
        exact norm_sum_e_le_geomBound _ _ _
    _ ≤ 2*m+2*p*(1+log p) := sum_geomBound_le p hp m 0
    _ ≤ 2*p*(2+log p) := by
      have hh : (m:ℝ)≤p := by exact_mod_cast hm
      linarith

private lemma one_character {p A B C a L h : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hA : ¬p∣A) (hL : L≤p) (hh : h≠0) (hhp : h<p) :
    ‖∑ z ∈ range L, e ((h:ℝ)*(A*(a+z)^2+B*(a+z)+C)/p)‖
      ≤ sqrt (6*p*(2+log p)) := by
  have hcop : Nat.Coprime (h*A) p := by
    exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
      (hp.dvd_mul.mp hd).elim (fun h' => hhp.not_ge (Nat.le_of_dvd (by omega) h')) hA)).symm
  have hi : Int.gcd ((h*A:ℕ):ℤ) (p:ℤ)=1 := by exact hcop
  have hW := weyl_quadratic hp.pos (hp.odd_of_ne_two hp2) hi
    ((h:ℝ)*B/p) ((h:ℝ)*C/p) a L
  have hterm : ∀ z : ℕ, ((((h*A:ℕ):ℤ):ℝ)/p*((a:ℤ)+z:ℝ)^2 +
      ((h:ℝ)*B/p)*((a:ℤ)+z:ℝ)+((h:ℝ)*C/p)) =
      (h:ℝ)*(A*(a+z)^2+B*(a+z)+C)/p := by
    intro z; push_cast; ring
  simp_rw [hterm] at hW
  have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hLR : (L:ℝ)≤p := by exact_mod_cast hL
  have hlog := Real.log_natCast_nonneg p
  apply Real.le_sqrt_of_sq_le
  apply hW.trans
  calc (2*(L:ℝ)/p+1)*(2*L+2*p*(1+log p))
      ≤ 3*(2*p+2*p*(1+log p)) := by
        gcongr
        rw [show (3:ℝ)=2+1 by norm_num]
        gcongr; exact (div_le_iff₀ hpr).mpr (by linarith)
    _ = _ := by ring

/-- An interval of at most `p` values of a nonconstant quadratic modulo an odd prime
hits `[0,m)` within `O(sqrt p * (log p)^(3/2))` of its uniform expectation.
All four polynomial coefficients, including the interval's starting location, are free. -/
theorem quadratic_interval_discrepancy {p A B C a L m : ℕ}
    (hp : p.Prime) (hp2 : p≠2) (hA : ¬p∣A) (hL : L≤p) (hm : m≤p) :
    abs (((range L).filter (fun z => (A*(a+z)^2+B*(a+z)+C) % p < m)).card - (L:ℝ)*m/p)
      ≤ 2*(2+log p)*sqrt (6*p*(2+log p)) := by
  let F (z : ℕ) := A*(a+z)^2+B*(a+z)+C
  let W (h : ℕ) := ∑ z ∈ range L, e ((h:ℝ)*(F z)/p)
  let K := sqrt (6*p*(2+log p))
  let U := (range p).erase 0
  have hzero : 0 ∈ range p := mem_range.mpr hp.pos
  have hs : (range m) ⊆ range p := fun x hx => mem_range.mpr ((mem_range.mp hx).trans_le hm)
  have he := card_filter_eq_fourier hp.pos hs F L
  have hz : fourier p (range m) 0 = m := by simp [Erdos727.fourier,e_zero]
  have hw : W 0 = L := by simp [W,e_zero]
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have he' : ((#((range L).filter fun z => F z % p < m):ℕ):ℂ) - ((L:ℂ)*m/p) =
      (1/p:ℂ)*∑ h ∈ U, fourier p (range m) h * W h := by
    simp only [mem_range] at he
    change _ = (1/p:ℂ)*∑ h ∈ range p, fourier p (range m) h * W h at he
    rw [he,←sum_erase_add _ _ hzero,hz,hw,mul_add]
    dsimp [U]
    field_simp; ring
  have hWu (h : ℕ) (hh : h∈U) : ‖W h‖ ≤ K := by
    obtain ⟨hh0,hhp⟩ := mem_erase.mp hh
    simpa [W,F,K] using one_character (a:=a) (B:=B) (C:=C) hp hp2 hA hL hh0 (mem_range.mp hhp)
  have hn := congrArg norm he'
  have hdiff : abs (((#((range L).filter fun z => F z % p < m):ℕ):ℝ) - (L:ℝ)*m/p)
      = (1/p:ℝ)*‖∑ h ∈ U, fourier p (range m) h * W h‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    simpa only [norm_mul,norm_div,norm_one,Complex.norm_natCast] using hn
  change abs (((#((range L).filter fun z => F z % p < m):ℕ):ℝ) - (L:ℝ)*m/p) ≤ _
  rw [hdiff]
  have hsum : ∑ h ∈ U, ‖fourier p (range m) h‖ ≤ ∑ h ∈ range p, ‖fourier p (range m) h‖ :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => norm_nonneg _)
  calc (1/p:ℝ)*‖∑ h ∈ U, fourier p (range m) h * W h‖
      ≤ (1/p:ℝ) * ∑ h ∈ U, ‖fourier p (range m) h‖ * K := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum (fun h hh => by rw [norm_mul]; gcongr; exact hWu h hh))
    _ ≤ (1/p:ℝ)*(2*p*(2+log p))*K := by
      rw [←sum_mul,mul_assoc]
      gcongr; exact hsum.trans (interval_l1 hp.pos hm)
    _ = _ := by dsimp [K]; field_simp

/-- The residues of the actual upper digit of the split cofactor are sampled
along a root progression `c=b+M*(a+z)`. A failed Kummer test requires
this digit to lie below one half. -/
theorem upper_digit_count {p M a b L : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hM : ¬p∣M) (hL : L≤p) :
    (((range L).filter (fun z => 2*(((b+M*(a+z))^2/M)%p) < p)).card : ℝ)
      ≤ (L:ℝ)*((p+1)/2 : ℕ)/p + 2*(2+log p)*sqrt (6*p*(2+log p)) := by
  have hMpos : 0<M := Nat.pos_of_ne_zero (fun hz => hM (hz ▸ dvd_zero _))
  have digit (w : ℕ) : (b+M*w)^2/M=M*w^2+2*b*w+b^2/M := by
    rw [show (b+M*w)^2=b^2+M*(M*w^2+2*b*w) by ring,
      Nat.add_mul_div_left _ _ hMpos,add_comm]
  have hfilter : (range L).filter (fun z => 2*(((b+M*(a+z))^2/M)%p) < p) =
      (range L).filter (fun z => (M*(a+z)^2+(2*b)*(a+z)+b^2/M)%p < (p+1)/2) := by
    apply filter_congr; intro z _; rw [digit]; omega
  rw [hfilter]
  have hm : (p+1)/2≤p := by omega
  have h := quadratic_interval_discrepancy (a:=a) (B:=2*b) (C:=b^2/M) hp hp2 hM hL hm
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans h))

end OMA.QuadraticInterval

#print axioms OMA.QuadraticInterval.quadratic_interval_discrepancy

#print axioms OMA.QuadraticInterval.upper_digit_count
