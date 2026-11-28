import State
import Bridge

/-! Initial residual state for the exhaustive search of prime-power components. -/
namespace OMA.ComponentSearch

theorem initial_tail {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) :
    Tail (b+1) 2 2 1 [] (componentList n) := by
  let H := component_spec h hb
  exact ⟨H.increasing,H.length_eq,H.ge_two,H.primePower,H.distinctBases,H.containsTwo,
    by simpa using H.balance⟩

theorem initial_two_floor {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : (n.primeFactors.erase 2).card = b) {x : ℕ} (hx : x ∈ componentList n)
    (h2 : x.minFac = 2) : 2^(b-1) ≤ x := by
  obtain ⟨p,hp,rfl⟩ := mem_componentList.mp hx
  rw [component_minFac hp] at h2
  subst p
  exact Nat.pow_le_pow_right (by decide) (lower_bound_two h hb)

end OMA.ComponentSearch
