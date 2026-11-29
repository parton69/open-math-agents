import Bal
import Doneno5
import Doneno7
import Donewith13
import Donenone
import Doneno31
import Doneno223

/-! Consequences of the four finite successor-forest certificates for the exceptional prime 257. -/
namespace OMA.UnitaryForest
set_option maxRecDepth 16384

/-- In the large-valuation branch, 13 is absent and 19,31,223 are all forced simple primes. -/
theorem forced257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24 ≤ padicValNat 2 n) :
    ¬13 ∣ n ∧ 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n := by
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hz : p≠257) : p∈P ↔ p∣n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h => Nat.dvd_of_mem_primeFactors h.1.2,fun h => ⟨⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,h,hn.2.ne'⟩⟩,hz⟩⟩
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  have start : St P [] 2 := ⟨by simp,by simp, fun q hq hlt => by
    have := (C.primes _ hq).1.two_le
    omega⟩
  have unblocked (p q : ℕ) (h : p∉P) (hq : q∈P) :
      (q != 2 && q != 257 && q != p) = true := by
    have h2 := (C.primes _ hq).2
    have hz : q≠257 := fun e => (Finset.mem_filter.mp hq).2 (Finset.mem_singleton.mpr e)
    have hb : q≠p := fun e => h (e ▸ hq)
    simp [h2,hz,hb]
  have h5p : 5 ∈ P := by
    by_contra h
    exact no5.ruled P C (by norm_num) lo hi (fun q hq => unblocked 5 q h hq) start
  have h7p : 7 ∈ P := by
    by_contra h
    exact no7.ruled P C (by norm_num) lo hi (fun q hq => unblocked 7 q h hq) start
  have h3p : 3 ∈ P := C.close 3 (by decide) (by decide) (by decide) 5 h5p (by decide)
  have had := allowed C h5p
  have small (p : ℕ) (hp : p∈P) (hlt : p<32) : p ∈ [3,5,7,13,19,31] := by
    have htab : ∀ p : Fin 32, (p:ℕ).Prime → p.val≠2 →
        (decide (p.val≤5) || decide (p.val%3=1))=true → p.val∈[3,5,7,13,19,31] := by decide +kernel
    exact htab ⟨p,hlt⟩ (C.primes _ hp).1 (C.primes _ hp).2 (had p hp)
  have h13 : 13 ∉ P := by
    intro h
    apply with13.ruled P C (by norm_num) lo hi had
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 13∈P from ⟨h3p,h5p,h7p,h⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  have h19 : 19 ∈ P := by
    by_contra h
    apply none.ruled P C (by norm_num) lo hi had
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P from ⟨h3p,h5p,h7p⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp (by omega)
    have h1 : p≠13 := fun e => h13 (e ▸ hp)
    have h2 : p≠19 := fun e => h (e ▸ hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  have h31 : 31 ∈ P := by
    by_contra h
    apply no31.ruled P C (by norm_num) lo hi had
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P from ⟨h3p,h5p,h7p,h19⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp hlt
    have h1 : p≠13 := fun e => h13 (e ▸ hp)
    have h2 : p≠31 := fun e => h (e ▸ hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  have h223 : 223 ∈ P := by
    by_contra h
    have had' (q : ℕ) (hq : q∈P) : ((decide (q≤5) || decide (q%3=1)) && q != 223) = true := by
      have he : q≠223 := fun e => h (e ▸ hq)
      simp [had q hq,he]
    apply no223.ruled P C (by norm_num) lo hi had'
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P from ⟨h3p,h5p,h7p,h19,h31⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp hlt
    have h1 : p≠13 := fun e => h13 (e ▸ hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  exact ⟨fun h => h13 ((memP (by decide) (by decide) (by decide)).mpr h),
    (memP (by decide) (by decide) (by decide)).mp h3p,
    (memP (by decide) (by decide) (by decide)).mp h5p,
    (memP (by decide) (by decide) (by decide)).mp h7p,
    (memP (by decide) (by decide) (by decide)).mp h19,
    (memP (by decide) (by decide) (by decide)).mp h31,
    (memP (by norm_num) (by decide) (by decide)).mp h223⟩

#print axioms forced257
end OMA.UnitaryForest
