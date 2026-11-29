import Mathlib

/-! Finite arithmetic certificates for adjacent prime-profile statistics.
CurioSAI Lab, @parton69, Codex, gpt-6.2-astra. -/
namespace CurioSAI.ProfileDual

structure ProductTerm where
  left : Nat
  right : Nat
  price : Int

structure DualTable where
  width : Nat
  coordinates : Array (Array Int)
  counts : Array Nat
  terms : List ProductTerm
  program : Array (List (Nat × Int))
  scale : Int
  error : Int
  near : Bool

def atCoord (t : DualTable) (i c : Nat) : Int := (((t.coordinates[i]?).getD #[])[c]?).getD 0

def changeCoeff (a : Array Int) (k : Nat) (x : Int) := a.modify k (fun old => old+x)

def coefficients (t : DualTable) (i : Nat) : Array Int :=
  let v := (t.coordinates[i]?).getD #[]
  t.terms.foldl (fun a row =>
    let left := (v[row.left]?).getD 0
    let right := (v[row.right]?).getD 0
    changeCoeff (changeCoeff a row.right (row.price*left)) row.left (row.price*right))
    (Array.replicate t.width 0)

def rowProgram (t : DualTable) (i : Nat) := (t.program[i]?).getD []

def expanded (t : DualTable) (i : Nat) : Array Int :=
  (rowProgram t i).foldl (fun a e => changeCoeff a e.1 e.2) (Array.replicate t.width 0)

def score (t : DualTable) (i j : Nat) : Int :=
  let coords := (t.coordinates[j]?).getD #[]
  (rowProgram t i).foldl (fun old e => old+e.2*((coords[e.1]?).getD 0)) 0

def twiceCost (t : DualTable) (i j : Nat) : Int :=
  let x := (t.counts[i]?).getD 0
  let y := (t.counts[j]?).getD 0
  if t.near then (if x+y≤1 then 2 else 0) else ((x:ℤ)-(y:ℤ)).natAbs

def rowOK (t : DualTable) (i : Nat) : Bool :=
  (coefficients t i == expanded t i) &&
    (List.range t.counts.size).all (fun j => decide (score t i j ≤ t.scale*twiceCost t i j+t.error))

def page (t : DualTable) (k : Nat) : Bool :=
  (List.range 8).all (fun r => rowOK t (8*k+r))

theorem bounds_of_pages (t : DualTable) (h : ∀ k < 16, page t k = true)
    (i j : Nat) (hi : i < 128) (hj : j < t.counts.size) :
    coefficients t i = expanded t i ∧ score t i j ≤ t.scale * twiceCost t i j + t.error := by
  have hp := h (i/8) (by omega)
  have ha := List.all_eq_true.mp hp (i%8) (List.mem_range.mpr (by omega : i%8<8))
  have eq : 8*(i/8)+i%8=i := by omega
  rw [eq] at ha
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp ha
  exact ⟨beq_iff_eq.mp hc, of_decide_eq_true (List.all_eq_true.mp hs j (List.mem_range.mpr hj))⟩

/-- Pointwise price inequalities integrate against every admissible joint measure. -/
theorem integral_bound {ι : Type*} [Fintype ι] (m c price : ι → ι → ℝ) (err : ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (total : ∑ i, ∑ j, m i j = 1)
    (pointwise : ∀ i j, price i j ≤ c i j + err) :
    (∑ i, ∑ j, m i j * price i j) - err ≤ ∑ i, ∑ j, m i j*c i j := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (pointwise i j) (hm i j)))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul] at bound
  linarith

end CurioSAI.ProfileDual
