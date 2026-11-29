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


namespace OMA.Official424
theorem prime_2 : Nat.Prime 2 := by decide +kernel

theorem prime_53 : Nat.Prime 53 := by decide +kernel

theorem prime_5 : Nat.Prime 5 := by decide +kernel

theorem prime_7 : Nat.Prime 7 := by decide +kernel

theorem prime_281 : Nat.Prime 281 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,3),(5,1),(7,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

theorem prime_3 : Nat.Prime 3 := by decide +kernel

theorem prime_29 : Nat.Prime 29 := by decide +kernel

theorem prime_193 : Nat.Prime 193 := by decide +kernel

theorem prime_773 : Nat.Prime 773 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(193,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_193

theorem prime_2690041 : Nat.Prime 2690041 := by
  apply OMA.Pratt.verify (g:=11) (fs:=[(2,3),(3,1),(5,1),(29,1),(773,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_773

theorem prime_11 : Nat.Prime 11 := by decide +kernel

theorem prime_2437 : Nat.Prime 2437 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(3,1),(7,1),(29,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29

theorem prime_214457 : Nat.Prime 214457 := by
  apply OMA.Pratt.verify (g:=6) (fs:=[(2,3),(11,1),(2437,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_2437

theorem prime_212312431 : Nat.Prime 212312431 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,2),(5,1),(11,1),(214457,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_214457

theorem prime_17 : Nat.Prime 17 := by decide +kernel

theorem prime_307 : Nat.Prime 307 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,1),(3,2),(17,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

theorem prime_5527 : Nat.Prime 5527 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,1),(3,2),(307,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_307

theorem prime_13 : Nat.Prime 13 := by decide +kernel

theorem prime_7151 : Nat.Prime 7151 := by
  apply OMA.Pratt.verify (g:=7) (fs:=[(2,1),(5,2),(11,1),(13,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_13

theorem prime_14303 : Nat.Prime 14303 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,1),(7151,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_7151

theorem prime_85819 : Nat.Prime 85819 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,1),(3,1),(14303,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_14303

theorem prime_28607 : Nat.Prime 28607 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,1),(14303,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_14303

theorem prime_20597041 : Nat.Prime 20597041 := by
  apply OMA.Pratt.verify (g:=7) (fs:=[(2,4),(3,2),(5,1),(28607,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_28607

theorem prime_7070469846317 : Nat.Prime 7070469846317 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(85819,1),(20597041,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_85819
  · exact prime_20597041

theorem prime_43 : Nat.Prime 43 := by decide +kernel

theorem prime_431 : Nat.Prime 431 := by
  apply OMA.Pratt.verify (g:=7) (fs:=[(2,1),(5,1),(43,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43

theorem prime_127 : Nat.Prime 127 := by decide +kernel

theorem prime_47 : Nat.Prime 47 := by decide +kernel

theorem prime_659 : Nat.Prime 659 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,1),(7,1),(47,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_47

theorem prime_3373 : Nat.Prime 3373 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,2),(3,1),(281,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_281

theorem prime_647617 : Nat.Prime 647617 := by
  apply OMA.Pratt.verify (g:=15) (fs:=[(2,6),(3,1),(3373,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3373

theorem prime_1783 : Nat.Prime 1783 := by
  apply OMA.Pratt.verify (g:=10) (fs:=[(2,1),(3,4),(11,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

theorem prime_21397 : Nat.Prime 21397 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(3,1),(1783,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1783

theorem prime_2054113 : Nat.Prime 2054113 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,5),(3,1),(21397,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_21397

theorem prime_24649357 : Nat.Prime 24649357 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(3,1),(2054113,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2054113

theorem prime_601209015715120237651 : Nat.Prime 601209015715120237651 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,2),(5,2),(127,1),(659,1),(647617,1),(24649357,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_127
  · exact prime_659
  · exact prime_647617
  · exact prime_24649357

theorem prime_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,2),(431,1),(601209015715120237651,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_431
  · exact prime_601209015715120237651

theorem prime_197 : Nat.Prime 197 := by decide +kernel

theorem prime_421 : Nat.Prime 421 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(3,1),(5,1),(7,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

theorem prime_97 : Nat.Prime 97 := by decide +kernel

theorem prime_163 : Nat.Prime 163 := by decide +kernel

theorem prime_653 : Nat.Prime 653 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(163,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_163

theorem prime_3919 : Nat.Prime 3919 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,1),(653,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_653

theorem prime_19 : Nat.Prime 19 := by decide +kernel

theorem prime_23 : Nat.Prime 23 := by decide +kernel

theorem prime_131 : Nat.Prime 131 := by decide +kernel

theorem prime_1049 : Nat.Prime 1049 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,3),(131,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_131

theorem prime_59593691 : Nat.Prime 59593691 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,1),(5,1),(13,1),(19,1),(23,1),(1049,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_19
  · exact prime_23
  · exact prime_1049

theorem prime_4382485688481880477 : Nat.Prime 4382485688481880477 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,2),(3,1),(7,3),(47,1),(97,1),(3919,1),(59593691,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_47
  · exact prime_97
  · exact prime_3919
  · exact prime_59593691

theorem prime_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,1),(3,2),(197,1),(421,1),(4382485688481880477,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_197
  · exact prime_421
  · exact prime_4382485688481880477

theorem prime_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,1),(11,1),(6542463879821190980177083,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_6542463879821190980177083

theorem prime_31 : Nat.Prime 31 := by decide +kernel

theorem prime_37 : Nat.Prime 37 := by decide +kernel

theorem prime_3109 : Nat.Prime 3109 := by
  apply OMA.Pratt.verify (g:=6) (fs:=[(2,2),(3,1),(7,1),(37,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37

theorem prime_12437 : Nat.Prime 12437 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(3109,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_3109

theorem prime_271 : Nat.Prime 271 := by
  apply OMA.Pratt.verify (g:=6) (fs:=[(2,1),(3,3),(5,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

theorem prime_2711 : Nat.Prime 2711 := by
  apply OMA.Pratt.verify (g:=7) (fs:=[(2,1),(5,1),(271,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_271

theorem prime_15809 : Nat.Prime 15809 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,6),(13,1),(19,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_19

theorem prime_2371351 : Nat.Prime 2371351 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,1),(5,2),(15809,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_15809

theorem prime_205719441953 : Nat.Prime 205719441953 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,5),(2711,1),(2371351,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2711
  · exact prime_2371351

theorem prime_19267 : Nat.Prime 19267 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,1),(13,2),(19,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_19

theorem prime_77069 : Nat.Prime 77069 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(19267,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_19267

theorem prime_41 : Nat.Prime 41 := by decide +kernel

theorem prime_61 : Nat.Prime 61 := by decide +kernel

theorem prime_30237091 : Nat.Prime 30237091 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,1),(3,1),(5,1),(13,1),(31,1),(41,1),(61,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_41
  · exact prime_61

theorem prime_195748758767437 : Nat.Prime 195748758767437 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,2),(3,1),(7,1),(77069,1),(30237091,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_77069
  · exact prime_30237091

theorem prime_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,4),(31,1),(12437,1),(205719441953,1),(195748758767437,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_12437
  · exact prime_205719441953
  · exact prime_195748758767437

theorem prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,3),(7,1),(5527,1),(7070469846317,1),(4664179543917902803696459,1),(143934205356066201563895827,1),(248411481702484405280107514962673,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_5527
  · exact prime_7070469846317
  · exact prime_4664179543917902803696459
  · exact prime_143934205356066201563895827
  · exact prime_248411481702484405280107514962673

theorem prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,5),(53,1),(281,1),(2690041,1),(212312431,1),(364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_281
  · exact prime_2690041
  · exact prime_212312431
  · exact prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057

theorem prime_101 : Nat.Prime 101 := by decide +kernel

theorem prime_25301 : Nat.Prime 25301 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,2),(5,2),(11,1),(23,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_23

theorem prime_191 : Nat.Prime 191 := by decide +kernel

theorem prime_383 : Nat.Prime 383 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,1),(191,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_191

theorem prime_109 : Nat.Prime 109 := by decide +kernel

theorem prime_31393 : Nat.Prime 31393 := by
  apply OMA.Pratt.verify (g:=5) (fs:=[(2,5),(3,2),(109,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109

theorem prime_103 : Nat.Prime 103 := by decide +kernel

theorem prime_7829 : Nat.Prime 7829 := by
  apply OMA.Pratt.verify (g:=2) (fs:=[(2,2),(19,1),(103,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_103

theorem prime_1831987 : Nat.Prime 1831987 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,2),(13,1),(7829,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_7829

theorem prime_813402229 : Nat.Prime 813402229 := by
  apply OMA.Pratt.verify (g:=6) (fs:=[(2,2),(3,1),(37,1),(1831987,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_1831987

theorem prime_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,1),(3,1),(43,1),(383,1),(31393,1),(813402229,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_383
  · exact prime_31393
  · exact prime_813402229

theorem prime_4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := by
  apply OMA.Pratt.verify (g:=3) (fs:=[(2,7),(5,1),(101,1),(25301,1),(2523228945996153559,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_101
  · exact prime_25301
  · exact prime_2523228945996153559

end OMA.Official424
#print axioms OMA.Official424.prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
#print axioms OMA.Official424.prime_4126631533969610752526181761
