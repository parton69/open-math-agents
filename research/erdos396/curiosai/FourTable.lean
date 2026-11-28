import Mathlib

/-! Residue and polynomial certificates for the simultaneous product at
offsets 0, 1, 2 and 171. -/
namespace OMA.FourShift

def endpoint (t : ℤ) := 840*t^2+782*t+182

theorem split_factors (t : ℤ) :
    let x := 840*t+391
    840 * endpoint t = (x-1)*(x+1) ∧
    840 * (endpoint t-1) = (x-29)*(x+29) ∧
    840 * (endpoint t-2) = (x-41)*(x+41) ∧
    840 * (endpoint t-171) = (x-379)*(x+379) := by
  dsimp [endpoint]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Each pair gives 391-s and the truth value of s<0. -/
def roots : List (ℕ × Bool) :=
  [(390,false),(392,true),(362,false),(420,true),
   (350,false),(432,true),(12,false),(770,true)]

def units := (List.range 840).filter (fun a => a.gcd 840 == 1)
def digitNumerator (a b : ℕ) := ((b*(a^11 % 840))^2) % 840

theorem inverse_of_unit : ∀ a : Fin 840, a.val.gcd 840 = 1 → a.val^12%840 = 1 := by
  decide +kernel

/-- Positive bad-digit residues and the complete bad-class masses per signed root. -/
theorem eight_root_classes :
    units.length = 192 ∧
    (roots.map fun s => (units.filter fun a => digitNumerator a s.1 < 420 &&
        (0 < digitNumerator a s.1 || !s.2)).length) = [64,0,64,0,0,32,32,0] ∧
    (roots.all fun s => units.all fun a =>
        digitNumerator a s.1 != 420 && (s.2 || digitNumerator a s.1 != 0)) = true := by
  decide +kernel

end OMA.FourShift
#print axioms OMA.FourShift.split_factors
#print axioms OMA.FourShift.inverse_of_unit
#print axioms OMA.FourShift.eight_root_classes
