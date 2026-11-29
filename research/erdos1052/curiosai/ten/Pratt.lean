import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Small Lucas / Pratt certificates. The list of prime factors and the Lucas witness
may come from any source. Exact factorization and all modular powers are kernel checked. -/
namespace OMA.Pratt

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => if n=0 then [] else (n%2==1) :: digits k (n/2)

def expValue : List Bool → ℕ
  | [] => 0
  | b::bs => 2*expValue bs + (if b then 1 else 0)

def residue (p a : ℕ) : List Bool → ℕ
  | [] => 1%p
  | b::bs => let r := residue p a bs
             (r*r*(if b then a else 1))%p

theorem residue_cast (p a : ℕ) (bs : List Bool) :
    (residue p a bs : ZMod p) = (a : ZMod p) ^ expValue bs := by
  induction bs with
  | nil => simp [residue,expValue,ZMod.natCast_mod]
  | cons b bs ih =>
    cases b <;> simp [residue,expValue,ZMod.natCast_mod,ih,pow_add,pow_mul',pow_two]

def checkedPow (p g n : ℕ) (one : Bool) :=
  let bs := digits (n.log2 + 1) n
  let r := residue p g bs
  (expValue bs == n) && (r < p) && ((r == 1) == one)

private theorem checked_one {p g n : ℕ} (h : checkedPow p g n true = true) :
    (g : ZMod p)^n=1 := by
  unfold checkedPow at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hn,_⟩,hr⟩ := h
  rw [←hn, ←residue_cast, hr]
  simp

private theorem checked_ne {p g n : ℕ} (hp : 1 < p) (h : checkedPow p g n false = true) :
    (g : ZMod p)^n≠1 := by
  unfold checkedPow at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨hn,hb⟩,hr⟩ := h
  intro hh
  rw [← hn, ←residue_cast] at hh
  have he := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hb, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at he
  exact hr he

def factorProduct (fs : List (ℕ × ℕ)) : ℕ := (fs.map (fun f => f.1^f.2)).prod

private theorem factor_present {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hf : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ factorProduct fs) : ∃ f ∈ fs, q=f.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    change q ∣ f.1^f.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact ⟨f, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq (hf f List.mem_cons_self)).mp
        (hq.dvd_of_dvd_pow hd)⟩
    · obtain ⟨w,hw,he⟩ := ih (fun w hw => hf _ (List.mem_cons_of_mem _ hw)) hd
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

def valid (p g : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && (factorProduct fs == p-1) && checkedPow p g (p-1) true &&
    fs.all (fun f => checkedPow p g ((p-1)/f.1) false)

theorem verify {p g : ℕ} {fs : List (ℕ × ℕ)} (hv : valid p g fs = true)
    (hf : ∀ f ∈ fs, f.1.Prime) : p.Prime := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hv
  obtain ⟨⟨⟨hp,hfac⟩,hs⟩,hn⟩ := hv
  refine lucas_primality p (g : ZMod p) (checked_one hs) ?_
  intro q hq hd
  obtain ⟨f,hf',rfl⟩ := factor_present hq hf (hfac ▸ hd)
  exact checked_ne hp (hn f hf')

end OMA.Pratt
#print axioms OMA.Pratt.verify
