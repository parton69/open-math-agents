/-
Equality classification for the optimal divisor-block cubic inequality.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.
The attaining arithmetic tuple is unique; its smaller factor is composite.
-/
import OptimalAbundance

namespace WeirdAbundance.OptimalEquality

set_option maxHeartbeats 2000000


private lemma quadratic_coefficient (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 3*y ≤ 5*x) : 0 ≤ 10*x^2-3*y^2 := by
  have hp : 0 ≤ (5*x-3*y)*(5*x+3*y) :=
    mul_nonneg (by omega) (by positivity)
  nlinarith only [hp, sq_nonneg x]

private lemma cubic_coefficient (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 3*y ≤ 5*x) : 0 ≤ 10*x^3-y^3 := by
  have hp : 0 ≤ (5*x-3*y)*(25*x^2+15*x*y+9*y^2) :=
    mul_nonneg (by omega) (by positivity)
  have hc : 0 ≤ x^3 := pow_nonneg hx 3
  nlinarith only [hp, hc]


/-- Strict affine comparison when the parameter moves right of the endpoint. -/
lemma affine_strict (E0 M0 A t u : ℤ)
    (hE0 : 0 < E0) (hM0 : 0 ≤ M0) (hA : 0 ≤ A) (ht : 0 < t) (hu : 0 < u)
    (hslope : 3 * A * M0 ≤ 5 * t * E0) :
    (E0 + A * u) ^ 3 * M0 ^ 5 < E0 ^ 3 * (M0 + t * u) ^ 5 := by
  have hc1 : 0 ≤ 5 * t * E0 - 3 * A * M0 := by omega
  have hs : 3 * (A * M0) ≤ 5 * (t * E0) := by nlinarith only [hslope]
  have hc2 : 0 ≤ 10 * (t * E0) ^ 2 - 3 * (A * M0) ^ 2 :=
    quadratic_coefficient (t * E0) (A * M0) (by positivity) (by positivity) hs
  have hc3 : 0 ≤ 10 * (t * E0) ^ 3 - (A * M0) ^ 3 :=
    cubic_coefficient (t * E0) (A * M0) (by positivity) (by positivity) hs
  have hp1 : 0 ≤ E0 ^ 2 * M0 ^ 4 * (5 * t * E0 - 3 * A * M0) * u :=
    mul_nonneg (mul_nonneg (by positivity) hc1) hu.le
  have hp2 : 0 ≤ E0 * M0 ^ 3 *
      (10 * (t * E0) ^ 2 - 3 * (A * M0) ^ 2) * u ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hc2) (sq_nonneg u)
  have hp3 : 0 ≤ M0 ^ 2 * (10 * (t * E0) ^ 3 - (A * M0) ^ 3) * u ^ 3 :=
    mul_nonneg (mul_nonneg (sq_nonneg M0) hc3) (pow_nonneg hu.le 3)
  have hp4 : 0 ≤ 5 * E0 ^ 3 * M0 * t ^ 4 * u ^ 4 := by positivity
  have hp5 : 0 < E0 ^ 3 * t ^ 5 * u ^ 5 := by positivity
  apply sub_pos.mp
  calc
    0 < E0 ^ 2 * M0 ^ 4 * (5 * t * E0 - 3 * A * M0) * u +
        E0 * M0 ^ 3 * (10 * (t * E0) ^ 2 - 3 * (A * M0) ^ 2) * u ^ 2 +
        M0 ^ 2 * (10 * (t * E0) ^ 3 - (A * M0) ^ 3) * u ^ 3 +
        5 * E0 ^ 3 * M0 * t ^ 4 * u ^ 4 + E0 ^ 3 * t ^ 5 * u ^ 5 := by omega
    _ = E0 ^ 3 * (M0 + t * u) ^ 5 - (E0 + A * u) ^ 3 * M0 ^ 5 := by ring


private lemma endpoint_signs (t B : ℤ) (ht : 2 ≤ t) (hB : 1 ≤ B) :
    0 < (t + 2) * B ^ 2 + (t + 1) * B - 1 ∧
      0 < (t + 1) * B + t ∧ 0 ≤ (t + 1) * B - 1 := by
  have ht0 : 0 < t := by omega
  have hB0 : 0 < B := by omega
  have hp : 1 ≤ (t + 1) * B := by
    have h := mul_le_mul (show (1 : ℤ) ≤ t + 1 by omega) hB
      (by norm_num : (0 : ℤ) ≤ 1) (show 0 ≤ t + 1 by omega)
    simpa using h
  have hn : 0 < (t + 2) * B ^ 2 := by positivity
  exact ⟨by omega, by positivity, by omega⟩

/-- The d-endpoint comparison is strict unless d equals B+1. -/
lemma d_endpoint_strict (t B d : ℤ) (ht : 2 ≤ t) (hB : t + 2 ≤ B)
    (hd : B + 1 < d) :
    (((t + 1) * B - 1) * d + B ^ 2 + B) ^ 3 * ((t + 1) * B + t) ^ 5 <
      ((t + 2) * B ^ 2 + (t + 1) * B - 1) ^ 3 * (t * d + B) ^ 5 := by
  let E0 := (t + 2) * B ^ 2 + (t + 1) * B - 1
  let M0 := (t + 1) * B + t
  let A := (t + 1) * B - 1
  let u := d - B - 1
  obtain ⟨hE0, hM0, hA⟩ := endpoint_signs t B ht (by omega)
  change 0 < E0 at hE0
  change 0 < M0 at hM0
  change 0 ≤ A at hA
  have ht0 : 0 < t := by omega
  have hB0 : 0 ≤ B := by omega
  have hu : 0 < u := by dsimp [u]; omega
  have hcoeff : 0 ≤ 2 * t - 3 := by omega
  have hp : 0 ≤ 2 * t * A * (B + 1) + (2 * t - 3) * B ^ 2 + (5 * t + 3) * B := by
    positivity
  have hid : 5 * t * E0 - 3 * A * M0 =
      2 * t * A * (B + 1) + (2 * t - 3) * B ^ 2 + (5 * t + 3) * B := by
    dsimp [E0, A, M0]
    ring
  have hslope : 3 * A * M0 ≤ 5 * t * E0 := by rw [← hid] at hp; omega
  have h := affine_strict E0 M0 A t u hE0 hM0.le hA ht0 hu hslope
  have hE : E0 + A * u = ((t + 1) * B - 1) * d + B ^ 2 + B := by
    dsimp [E0, A, u]
    ring
  have hM : M0 + t * u = t * d + B := by dsimp [M0, u]; ring
  simpa only [hE, hM, E0, M0] using h


/-- The endpoint ratio is strictly increasing in B. -/
lemma endpoint_ratio_strict (t B C : ℤ) (ht : 2 ≤ t) (hB : 1 ≤ B) (hBC : B < C) :
    ((t + 2) * B ^ 2 + (t + 1) * B - 1) ^ 3 * ((t + 1) * C + t) ^ 5 <
      ((t + 2) * C ^ 2 + (t + 1) * C - 1) ^ 3 * ((t + 1) * B + t) ^ 5 := by
  let EB := (t + 2) * B ^ 2 + (t + 1) * B - 1
  let EC := (t + 2) * C ^ 2 + (t + 1) * C - 1
  let MB := (t + 1) * B + t
  let MC := (t + 1) * C + t
  obtain ⟨hEB, hMB, _⟩ := endpoint_signs t B ht hB
  change 0 < EB at hEB
  change 0 < MB at hMB
  have hMC : 0 < MC := (endpoint_signs t C ht (by omega)).2.1
  have hMM : MB < MC := by
    have h := mul_pos (show 0 < t + 1 by omega) (show 0 < C - B by omega)
    dsimp [MB, MC]
    nlinarith only [h]
  have hcross : EB * MC ^ 2 ≤ EC * MB ^ 2 :=
    OptimalMonotonicity.endpoint_square_ratio_increases t B C ht hB hBC.le
  have hp := pow_le_pow_left₀ (show 0 ≤ EB * MC ^ 2 by positivity) hcross 3
  have hp' : EB ^ 3 * MC ^ 6 ≤ EC ^ 3 * MB ^ 6 := by
    simpa only [mul_pow, ← pow_mul] using hp
  have hl : 0 < EB ^ 3 * MC ^ 5 := by positivity
  have hm := mul_lt_mul_of_pos_left hMM hl
  have hgoal : (EB ^ 3 * MC ^ 5) * MB < (EC ^ 3 * MB ^ 5) * MB := by
    calc
      (EB ^ 3 * MC ^ 5) * MB < (EB ^ 3 * MC ^ 5) * MC := hm
      _ = EB ^ 3 * MC ^ 6 := by
        exact (mul_assoc (EB ^ 3) (MC ^ 5) MC).trans
          (congrArg (fun z : ℤ => EB ^ 3 * z) (pow_succ MC 5).symm)
      _ ≤ EC ^ 3 * MB ^ 6 := hp'
      _ = (EC ^ 3 * MB ^ 5) * MB := by
        exact (congrArg (fun z : ℤ => EC ^ 3 * z) (pow_succ MB 5)).trans
          (mul_assoc (EC ^ 3) (MB ^ 5) MB).symm
  exact lt_of_mul_lt_mul_right hgoal hMB.le


/-- Equality after transferring an upper bound forces equality at both steps. -/
lemma transfer_equality (M E m e : ℤ) (hM : 0 < M) (_hm : 0 < m)
    (hcross : E ^ 3 * m ^ 5 ≤ e ^ 3 * M ^ 5)
    (hbound : 368484741360099 * e ^ 3 ≤ 388697347592000 * m ^ 5)
    (heq : 368484741360099 * E ^ 3 = 388697347592000 * M ^ 5) :
    368484741360099 * e ^ 3 = 388697347592000 * m ^ 5 ∧
      E ^ 3 * m ^ 5 = e ^ 3 * M ^ 5 := by
  have hboundrev : 388697347592000 * m ^ 5 ≤ 368484741360099 * e ^ 3 := by
    apply le_of_mul_le_mul_right _ (show 0 < M ^ 5 by positivity)
    calc
      (388697347592000 * m ^ 5) * M ^ 5 =
          (388697347592000 * M ^ 5) * m ^ 5 := by ring
      _ = (368484741360099 * E ^ 3) * m ^ 5 := by rw [heq]
      _ = 368484741360099 * (E ^ 3 * m ^ 5) := by ring
      _ ≤ 368484741360099 * (e ^ 3 * M ^ 5) :=
        mul_le_mul_of_nonneg_left hcross (by norm_num)
      _ = (368484741360099 * e ^ 3) * M ^ 5 := by ring
  have hboundeq := le_antisymm hbound hboundrev
  refine ⟨hboundeq, ?_⟩
  apply mul_left_cancel₀ (show (368484741360099 : ℤ) ≠ 0 by norm_num)
  calc
    368484741360099 * (E ^ 3 * m ^ 5) =
        (368484741360099 * E ^ 3) * m ^ 5 := by ring
    _ = (388697347592000 * M ^ 5) * m ^ 5 := by rw [heq]
    _ = (388697347592000 * m ^ 5) * M ^ 5 := by ring
    _ = (368484741360099 * e ^ 3) * M ^ 5 := by rw [hboundeq]
    _ = 368484741360099 * (e ^ 3 * M ^ 5) := by ring

/-- Equality in the positive signed-orbit estimate forces the unique tuple. -/
theorem positive_equality
    (M d p q E h s e : ℤ)
    (hM : 3 ≤ M)
    (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hqp : p < q)
    (hE : E = M * (p + 1) - d * q)
    (hh : 1 ≤ h) (hrem0 : 0 ≤ E - h * q) (hremq : E - h * q < q)
    (he0 : 0 < e) (hed : e < d)
    (hend : e + h * s < d)
    (hslo : 2 ≤ s)
    (hqmod : p ∣ q - s) (hemod : p ∣ d * (s + 1) - e)
    (hE0 : 0 < E)
    (hoptimal : 368484741360099 * E ^ 3 = 388697347592000 * M ^ 5) :
    M = 819 ∧ d = 82 ∧ p = 901 ∧ q = 8119 ∧ E = 72980 := by
  revert hoptimal
  have hp0 : 0 < p := by omega
  have hd0 : 0 < d := by omega
  have hs0 : 0 < s := by omega
  have hhs : s ≤ h * s := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ h - 1) (le_of_lt hs0)]
  have hsd : s < d := by omega
  rcases hqmod with ⟨t, htdef⟩
  have hqeq : q = t * p + s := by nlinarith only [htdef]
  have ht : 1 ≤ t := by
    by_contra hn
    have htp : t * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith only [hqp, hqeq, htp, hsd, hp, hM]
  rcases hemod with ⟨l, hldef⟩
  have heq : d * (s + 1) = l * p + e := by nlinarith only [hldef]
  have hl : 1 ≤ l := by
    by_contra hn
    have hlp : l * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith only [heq, hlp, hed, mul_nonneg (le_of_lt hd0) (le_of_lt hs0)]
  have hEeq : E = (M + 1 - d * t - l) * p - e := by
    rw [hqeq] at hE
    nlinarith only [hE, heq, hp]
  let j : ℤ := M + 1 - d * t - l - h * t
  have hreq : E - h * q = j * p - (e + h * s) := by
    dsimp [j]
    rw [hqeq, hEeq]
    ring
  have hj : 1 ≤ j := by
    by_contra hn
    have hjp : j * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have hhs0 : 0 ≤ h * s := by positivity
    nlinarith only [hjp, hreq, hrem0, he0, hhs0]
  have hjt : j ≤ t := by
    by_contra hn
    have hx : (t + 1) * p ≤ j * p := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith only [hx, hreq, hqeq, hp, hend, hremq, hsd, hdM]
  let r : ℤ := j - 1
  have hr : 0 ≤ r := by dsimp [r]; omega
  have hrt : r < t := by dsimp [r]; omega
  have hMeq : M = t * (d + h) + l + r := by dsimp [r, j]; ring
  let a : ℤ := s - l * (t + 1)
  have heeq : e = d * (a + 1) - l * (t * h + l + r) := by
    rw [hp, hMeq] at heq
    dsimp [a]
    nlinarith only [heq]
  have hprod : 0 < l * (t * h + l + r) := by positivity
  have ha : 0 ≤ a := by
    by_contra hn
    have hda : d * (a + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    nlinarith only [hda, heeq, hprod, he0]
  have hld : l * (t + 1) ≤ s := by dsimp [a] at ha; omega
  have hineq : d * a + h * (l + a) < l * (l + r) := by
    dsimp [a] at heeq ⊢
    nlinarith only [heeq, hend]
  have hhl : h < l + r := by
    by_contra hn
    have hmul : l * (l + r) ≤ l * h := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith only [hmul, hineq, mul_nonneg (by omega : 0 ≤ d) ha,
      mul_nonneg (by omega : 0 ≤ h) ha]
  have hhsd : h * s < d := by omega
  have hhsld := mul_le_mul_of_nonneg_left hld (show 0 ≤ h by omega)
  have hds : h * l * (t + 1) + 1 ≤ d := by
    have hx : h * l * (t + 1) < d := by nlinarith only [hhsd, hhsld]
    omega
  have hroom : h + 1 ≤ l + r := by omega
  have hdmul := mul_le_mul_of_nonneg_left hds (show 0 ≤ t by omega)
  have hscale : (t + 1) * (h * (l * t + 1) + 1) ≤ M := by
    nlinarith only [hdmul, hMeq, hroom]
  have hEc : E = (h * t + r + 1) * p - e := by
    rw [hEeq]
    nlinarith only [hMeq]
  have h1 : E < t * (h + 1) * p := by
    have hm := mul_le_mul_of_nonneg_right (show r + 1 ≤ t by omega) hp0.le
    nlinarith only [hm, hEc, he0]
  have htd : t * d < M := by
    have hhpos : 0 < t * h := by positivity
    nlinarith only [hMeq, hhpos, hl, hr]
  have htmul := mul_lt_mul_of_pos_left htd (show 0 < h + 1 by omega)
  have hbound : E < (h + 1) * (t + 1) * M := by
    rw [hp] at h1
    nlinarith only [h1, htmul]
  by_cases hlone : l = 1
  · subst l
    have hhr : h ≤ r := by omega
    have ht2 : 2 ≤ t := by omega
    have hdlarge : t + 1 < d := by omega
    have ha0 : a = 0 := by
      by_contra hn
      have ha1 : 1 ≤ a := by omega
      have hda := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ d by omega)
      have hpos : 0 ≤ h * (1 + a) := by positivity
      have hrt' : r + 1 ≤ t := by omega
      nlinarith only [hda, hdlarge, hineq, hrt', hpos]
    let B : ℤ := h * t + r + 1
    have hB : t + 2 ≤ B := by
      have hx := mul_le_mul_of_nonneg_right hh (show 0 ≤ t by omega)
      dsimp [B]
      nlinarith only [hx, hhr, hh]
    have hBmax : B ≤ t ^ 2 := by
      have hht : h ≤ t - 1 := by omega
      have hx := mul_le_mul_of_nonneg_right hht (show 0 ≤ t by omega)
      dsimp [B]
      nlinarith only [hx, hrt]
    have heB : e = d - B := by
      dsimp [B]
      rw [ha0] at heeq
      nlinarith only [heeq]
    have hdB : B + 1 ≤ d := by omega
    have hMB : M = t * d + B := by
      dsimp [B]
      nlinarith only [hMeq]
    have hEB : E = ((t + 1) * B - 1) * d + B ^ 2 + B := by
      have hx : E = B * p - e := by simpa only [B] using hEc
      rw [hp, hMB, heB] at hx
      nlinarith only [hx]
    let m0 : ℤ := (t + 1) * B + t
    let e0 : ℤ := (t + 2) * B ^ 2 + (t + 1) * B - 1
    have hdcompare := OptimalMonotonicity.d_endpoint t B d ht2 hB hdB
    rw [← hEB, ← hMB] at hdcompare
    change E ^ 3 * m0 ^ 5 ≤ e0 ^ 3 * M ^ 5 at hdcompare
    have hBcompare := OptimalMonotonicity.endpoint_ratio_increases t B (t ^ 2)
      ht2 (show 1 ≤ B by omega) hBmax
    have hmass : (t + 1) * t ^ 2 + t = SharpModelMaximum.mass t := by
      dsimp [SharpModelMaximum.mass]
      ring
    have hexcess : (t + 2) * (t ^ 2) ^ 2 + (t + 1) * t ^ 2 - 1 =
        SharpModelMaximum.excess t := by
      dsimp [SharpModelMaximum.excess]
      ring
    rw [hmass, hexcess] at hBcompare
    change e0 ^ 3 * SharpModelMaximum.mass t ^ 5 ≤
      SharpModelMaximum.excess t ^ 3 * m0 ^ 5 at hBcompare
    have ht0 : 0 < t := by omega
    have hB0 : 0 < B := by omega
    have hm0 : 0 < m0 := by dsimp [m0]; positivity
    have hmass0 : 0 < SharpModelMaximum.mass t := by
      dsimp [SharpModelMaximum.mass]
      positivity
    have hmax := SharpModelMaximum.maximum_certificate t ht2
    have hmid := OptimalPositive.transfer_bound m0 e0 (SharpModelMaximum.mass t)
      (SharpModelMaximum.excess t) hm0.le hmass0 hBcompare hmax
    intro hoptimal
    have heq1 := transfer_equality M E m0 e0 (by linarith only [hM])
      hm0 hdcompare hmid hoptimal
    have heq2 := transfer_equality m0 e0 (SharpModelMaximum.mass t)
      (SharpModelMaximum.excess t) hm0 hmass0 hBcompare hmax heq1.1
    have ht9 : t = 9 := (SharpModelMaximum.equality_iff_nine t ht2).mp heq2.1
    have hBeq : B = t ^ 2 := by
      by_contra hn
      have hstr := endpoint_ratio_strict t B (t ^ 2) ht2
        (by linarith only [hB, ht2]) (lt_of_le_of_ne hBmax hn)
      rw [hmass, hexcess] at hstr
      change e0 ^ 3 * SharpModelMaximum.mass t ^ 5 <
        SharpModelMaximum.excess t ^ 3 * m0 ^ 5 at hstr
      exact (ne_of_lt hstr) heq2.2
    have hdeq : d = B + 1 := by
      by_contra hn
      have hstr := d_endpoint_strict t B d ht2 hB (lt_of_le_of_ne hdB (fun heq => hn heq.symm))
      rw [← hEB, ← hMB] at hstr
      change E ^ 3 * m0 ^ 5 < e0 ^ 3 * M ^ 5 at hstr
      exact (ne_of_lt hstr) heq1.2
    have hB81 : B = 81 := by
      rw [ht9] at hBeq
      norm_num at hBeq
      exact hBeq
    have hd82 : d = 82 := by linarith only [hdeq, hB81]
    have hM819 : M = 819 := by
      rw [ht9, hd82, hB81] at hMB
      norm_num at hMB
      exact hMB
    have hE72980 : E = 72980 := by
      rw [ht9, hd82, hB81] at hEB
      norm_num at hEB
      exact hEB
    have hp901 : p = 901 := by linarith only [hp, hM819, hd82]
    have hq8119 : q = 8119 := by
      rw [hM819, hp901, hd82, hE72980] at hE
      linarith only [hE]
    exact ⟨hM819, hd82, hp901, hq8119, hE72980⟩
  · have hl2 : 2 ≤ l := by omega
    have hroom' : h + 2 ≤ l + t := by omega
    have hscale' : (t + 1) * (h * l * t + h + 1) ≤ M := by
      nlinarith only [hscale]
    have hsmall := OptimalPositive.large_ell_bound M E h t l (by omega) hE0.le hh ht hl2
      hroom' hscale' hbound
    have hM5 : 0 < M ^ 5 := by positivity
    intro hoptimal
    exfalso
    nlinarith only [hsmall, hM5, hoptimal]

/-- The optimal arithmetic cubic inequality has exactly one equality tuple. -/
theorem equality_iff {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) :
    368484741360099 * E ^ 3 = 388697347592000 * M ^ 5 ↔
      M = 819 ∧ d = 82 ∧ p = 901 ∧ q = 8119 ∧ E = 72980 := by
  constructor
  · intro hoptimal
    obtain ⟨o⟩ := General.general_orbit hM hd hdM hp hq hE hE0 hfree hEq
    by_cases hs : 0 ≤ o.s
    · have hslo : 2 ≤ o.s := by simpa only [abs_of_nonneg hs] using o.abs_lower
      exact positive_equality M d p q E o.h o.s o.e hM hd hdM hp hq hE
        o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt o.end_lt hslo
        o.q_congr o.e_congr hE0 hoptimal
    · have hs' : o.s ≤ 0 := (lt_of_not_ge hs).le
      have hslo : 2 ≤ -o.s := by simpa only [abs_of_nonpos hs'] using o.abs_lower
      have hneg : E ^ 3 < M ^ 5 := by
        apply OptimalNegative.negative_cube_lt M d p q E o.h (-o.s) o.e
          hM hd hdM hp hq hE o.h_pos o.rem_nonneg o.rem_lt o.e_pos o.e_lt
        · nlinarith only [o.end_pos]
        · exact hslo
        · simpa only [sub_eq_add_neg] using o.q_congr
        · have heq : o.e + d * (-o.s - 1) = -(d * (o.s + 1) - o.e) := by ring
          rw [heq]
          exact dvd_neg.mpr o.e_congr
        · exact hE0
      have hM0 : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℤ) < 3) hM
      have hM5 : 0 < M ^ 5 := pow_pos hM0 5
      exfalso
      nlinarith only [hneg, hoptimal, hM5]
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    norm_num

/-- A composite smaller factor is required at equality, so every other smaller
factor gives a strict inequality under the arithmetic hypotheses. -/
theorem block_free_strict_of_smaller_factor_ne {M d p q E : ℤ}
    (hM : 3 ≤ M) (hd : 2 ≤ d) (hdM : d < M)
    (hp : p = M + d) (hq : p < q)
    (hE : E = M * (p + 1) - d * q) (hE0 : 0 < E)
    (hfree : BlockFree M p q E) (hEq : q ≤ E) (hpne : p ≠ 901) :
    368484741360099 * E ^ 3 < 388697347592000 * M ^ 5 := by
  apply lt_of_le_of_ne
    (Optimal.block_free_subquadratic hM hd hdM hp hq hE hE0 hfree hEq)
  intro hoptimal
  exact hpne ((equality_iff hM hd hdM hp hq hE hE0 hfree hEq).mp hoptimal).2.2.1

open Finset

/-- For actual weird numbers whose excess reaches q, the optimal-model cubic
bound is strict because the unique equality tuple has p=901=17*53. -/
theorem weird_abundance_subquadratic_strict (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird)
    (hEq : (q : ℤ) ≤ (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) :
    368484741360099 * ((∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)) ^ 3 <
        388697347592000 * ((2 : ℤ) ^ (k + 1) - 1) ^ 5 := by
  let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
  let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
  have hdata := SmallOffset.weird_arithmetic_data k p q hk hp hq hpodd hqodd hpq hw
  change 3 ≤ M ∧ Odd M ∧ 2 ≤ (p : ℤ) - M ∧ Even ((p : ℤ) - M) ∧
    (p : ℤ) - M < M ∧ E = M * ((p : ℤ) + 1) - ((p : ℤ) - M) * q ∧
    0 < E ∧ BlockFree M p q E at hdata
  rcases hdata with ⟨hM, _, hd, _, hdM, hE, hE0, hfree⟩
  have hq' : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  have hpne : (p : ℤ) ≠ 901 := by
    intro hh
    have hpn : p = 901 := by exact_mod_cast hh
    rw [hpn] at hp
    norm_num at hp
  exact block_free_strict_of_smaller_factor_ne hM hd hdM
    (by ring : (p : ℤ) = M + ((p : ℤ) - M)) hq' hE hE0 hfree hEq hpne

/-- Actual weird prime tuples satisfy the dichotomy with a strict cubic branch. -/
theorem weird_strict_dichotomy (k p q : ℕ) (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) (hw : (2 ^ k * p * q).Weird) :
    let M : ℤ := (2 : ℤ) ^ (k + 1) - 1
    let E : ℤ := (∑ x ∈ (2 ^ k * p * q).divisors, (x : ℤ)) -
      2 * ((2 ^ k * p * q : ℕ) : ℤ)
    (E < q ∧ ((p : ℤ) - M + 1) * E < M * ((p : ℤ) + 1)) ∨
      ((q : ℤ) ≤ E ∧ 368484741360099 * E ^ 3 < 388697347592000 * M ^ 5) := by
  rcases Optimal.weird_abundance_dichotomy k p q hk hp hq hpodd hqodd hpq hw with
    hsmall | hlarge
  · exact Or.inl hsmall
  · exact Or.inr ⟨hlarge.1,
      weird_abundance_subquadratic_strict k p q hk hp hq hpodd hqodd hpq hw hlarge.1⟩

end WeirdAbundance.OptimalEquality
