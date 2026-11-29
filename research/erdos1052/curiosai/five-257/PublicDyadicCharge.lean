import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! A unitary-perfect integer whose only repeated odd prime is 257 has at most
two factors of 257 in its binary source. The five-divisor branch has exactly
one. CurioSAI Lab, parton69, Codex, gpt-6.2-astra. The LTE identity credits
ChristFollower873461's event note #200693. -/
namespace OMA.UnitarySeedCharge

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
private abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z}:Finset ℕ))

set_option maxRecDepth 8192 in
private theorem balance257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    :
    (∀ p ∈ simple n 257, p.Prime ∧ p ≠ 2) ∧
    (2^n.factorization 2+1)*(1+257^n.factorization 257)*∏ p∈simple n 257,(p+1) =
      2^(n.factorization 2+1)*257^n.factorization 257*∏ p∈simple n 257,p := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs1 (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hpz : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hpz ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  exact kernel_balance_one hn hzpf (by decide) hs1

private theorem prime_nonone {m : ℕ} (hm : m≠0) (hr : m%3=2) :
    ∃ p, p.Prime ∧ p∣m ∧ p%3≠1 := by
  by_contra! h
  have ind (xs : List ℕ) (hx : ∀ q∈xs, q%3=1) : xs.prod%3=1 := by
    induction xs with
    | nil => decide
    | cons q tail ih =>
      rw [List.prod_cons,Nat.mul_mod,hx q List.mem_cons_self,ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
  have hb := ind m.primeFactorsList (fun q hq => h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  rw [Nat.prod_primeFactorsList hm] at hb
  omega

private def block₁ : ℕ := (2^2056+1)/257^2
private def block₂ : ℕ := (2^528392+1)/((2^2056+1)*257)

set_option maxRecDepth 8192 in
theorem not_257_dvd_index {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) (d5 : 5∣n) : ¬257∣padicValNat 2 n := by
  intro hd
  have hp5 : 5∈simple n 257 := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d5,hn.2.ne'⟩⟩,by decide⟩
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hK (p : ℕ) (pp : p.Prime) (d : p∣257^n.factorization 257) : p∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp (pp.dvd_of_dvd_pow d))
  obtain ⟨_,seed,uniq,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp hK bal
  obtain ⟨p,prime,divisor,res⟩ := prime_nonone (m:=block₁) (by decide +kernel) (by decide +kernel)
  have p2 : p≠2 := fun eq => (by decide +kernel : ¬2∣block₁) (eq ▸ divisor)
  have pz : p≠257 := fun eq => (by decide +kernel : ¬257∣block₁) (eq ▸ divisor)
  have p3 : p≠3 := fun eq => (by decide +kernel : ¬3∣block₁) (eq ▸ divisor)
  have p5 : p≠5 := fun eq => (by decide +kernel : ¬5∣block₁) (eq ▸ divisor)
  have full : 2^2056+1∣2^(padicValNat 2 n)+1 := by
    obtain ⟨k,hk⟩ := hd
    have form : padicValNat 2 n=2056*(2*(k/16)+1) := by omega
    rw [form,pow_mul]
    exact (Odd.nat_add_dvd_pow_add_pow (2^2056) 1 (show Odd (2*(k/16)+1) from ⟨_,rfl⟩)) |>.trans (by simp)
  have pfull := divisor.trans ((by decide +kernel : block₁ ∣ 2^2056+1).trans full)
  have hpP := seed p prime p2 (by simpa using pz) (by simpa [Nat.factorization_def n Nat.prime_two,add_comm] using pfull)
  have nz : p%3≠0 := by
    intro h
    exact p3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have equal := uniq 3 (by decide) (by decide) (by decide) p hpP 5 hp5 (by omega) (by decide)
  exact p5 equal


set_option maxRecDepth 8192 in
theorem not_257_square_dvd_index {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) : ¬257^2∣padicValNat 2 n := by
  intro hd
  obtain ⟨hp,bal⟩ := balance257 hn hs
  have hK (p : ℕ) (pp : p.Prime) (d : p∣257^n.factorization 257) : p∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp (pp.dvd_of_dvd_pow d))
  obtain ⟨_,seed,uniq,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp hK bal
  obtain ⟨k,hk⟩ := hd
  norm_num only [Nat.reducePow] at hk
  have form : padicValNat 2 n=528392*(2*(k/16)+1) := by omega
  have full : 2^528392+1∣2^(padicValNat 2 n)+1 := by
    rw [form,pow_mul]
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow (2^528392) 1 (show Odd (2*(k/16)+1) from ⟨_,rfl⟩))
  have wit (m : ℕ) (nz : m≠0) (r : m%3=2) (h2 : ¬2∣m) (hz : ¬257∣m)
      (hfull : m∣2^(padicValNat 2 n)+1) : ∃ q, q∣m ∧ q∈simple n 257 ∧ 3∣q+1 := by
    obtain ⟨q,qpr,d,c⟩ := prime_nonone nz r
    have q2 : q≠2 := fun e => h2 (e ▸ d)
    have qz : q≠257 := fun e => hz (e ▸ d)
    have nq3 : q%3≠0 := by
      intro h
      have qe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qpr).mp (Nat.dvd_of_mod_eq_zero h)
      have z := qe ▸ d
      omega
    refine ⟨q,d,seed q qpr q2 (by simpa using qz) ?_,by omega⟩
    simpa [Nat.factorization_def n Nat.prime_two,add_comm] using d.trans hfull
  obtain ⟨q,qd,qm,q3⟩ := wit block₁ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ((by decide +kernel : block₁∣2^528392+1).trans full)
  obtain ⟨r,rd,rm,r3⟩ := wit block₂ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ((by decide +kernel : block₂∣2^528392+1).trans full)
  have eq := uniq 3 (by decide) (by decide) (by decide) q qm r rm q3 r3
  have unit := Nat.dvd_gcd qd (eq ▸ rd)
  rw [show block₁.gcd block₂=1 by decide +kernel] at unit
  exact (hp q qm).1.not_dvd_one unit

private theorem residue_of_dvd {a : ℕ} (h : 257 ∣ 2^a+1) : a%16=8 := by
  have eqr : ((2:ZMod 257)^a)=(2:ZMod 257)^(a%16) := by
    conv_lhs => rw [←Nat.mod_add_div a 16,pow_add,pow_mul]
    rw [show (2:ZMod 257)^16=1 by decide,one_pow,mul_one]
  have ha := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at ha
  rw [eqr] at ha
  exact (by decide : ∀r∈List.range 16, ((2:ZMod 257)^r+1=0) → r=8) _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) ha

/-- The LTE formula recorded by ChristFollower873461 in note #200693. -/
private theorem binary_lte (a : ℕ) (ha : a%16=8) :
    padicValNat 257 (2^a+1)=1+padicValNat 257 a := by
  letI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  let u:=a/8
  have hu : a=8*u := by dsimp [u];omega
  have odd : Odd u := by apply Nat.odd_iff.mpr;dsimp [u];omega
  have th := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1) (by decide) (by decide) (by decide) odd
  have hv : padicValNat 257 (256+1)=1 := by norm_num [padicValNat.self]
  have h8 : padicValNat 257 8=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [hu,pow_mul,padicValNat.mul (by decide : 8≠0) odd.pos.ne',h8,zero_add]
  simpa only [one_pow,show (2:ℕ)^8=256 by decide,hv] using th

theorem binary_charge_le_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    padicValNat 257 (2^(padicValNat 2 n)+1) ≤ 2 := by
  let a:=padicValNat 2 n
  by_cases h : 257∣2^a+1
  · have ha:=residue_of_dvd h
    have bad:=not_257_square_dvd_index hn hs ha
    haveI : Fact (Nat.Prime 257):=⟨by norm_num⟩
    have lim : padicValNat 257 a<2 := by
      by_contra! ge
      exact bad ((padicValNat_dvd_iff_le (p:=257) (by omega : a≠0)).mpr ge)
    change padicValNat 257 (2^a+1)≤2
    rw [binary_lte a ha];omega
  · change padicValNat 257 (2^a+1)≤2
    rw [padicValNat.eq_zero_of_not_dvd h];decide

theorem binary_charge_eq_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) (d5 : 5∣n) :
    padicValNat 257 (2^(padicValNat 2 n)+1)=1 := by
  rw [binary_lte _ ha,padicValNat.eq_zero_of_not_dvd (not_257_dvd_index hn hs ha d5),add_zero]

end OMA.UnitarySeedCharge
#print axioms OMA.UnitarySeedCharge.not_257_dvd_index
#print axioms OMA.UnitarySeedCharge.not_257_square_dvd_index
#print axioms OMA.UnitarySeedCharge.binary_charge_le_two
#print axioms OMA.UnitarySeedCharge.binary_charge_eq_one
