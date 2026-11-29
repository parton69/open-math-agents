import StableFam0Mask0
import StableFam0Mask1
import StableFam0Mask2
import StableFam0Mask3
import StableFam0Mask4
import StableFam0Mask5
import StableFam0Mask6
import StableFam0Mask7

namespace OMA.UnitaryForest.Base10.StableFam0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem impossible {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (known : ∀p∈([3, 5, 7, 19, 31, 223, 607, 3967]:List ℕ),p∈P) : False := by
  have gap := C.gap known (by decide) (by decide +kernel : jumpOk [3, 5, 7, 19, 31, 223, 607, 3967] 5057=true)
  have g0 : (∀p∈[3, 5, 19, 607],p∈F) ∨ (∀p∈[3, 5, 19, 607],p∈G) := by
    apply C.monochromatic (r:=3) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e5 := C.same 5 (known _ (by decide)) 3 (known _ (by decide)) (by decide)
    have e19 := C.same 19 (known _ (by decide)) 5 (known _ (by decide)) (by decide)
    have e607 := C.same 607 (known _ (by decide)) 19 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl|rfl|rfl
    · exact Iff.rfl
    · exact e5
    · exact (e19).trans e5
    · exact ((e607).trans e19).trans e5
  have g1 : (∀p∈[7, 223],p∈F) ∨ (∀p∈[7, 223],p∈G) := by
    apply C.monochromatic (r:=7) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e223 := C.same 223 (known _ (by decide)) 7 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl
    · exact Iff.rfl
    · exact e223
  have g2 : (∀p∈[31, 3967],p∈F) ∨ (∀p∈[31, 3967],p∈G) := by
    apply C.monochromatic (r:=31) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e3967 := C.same 3967 (known _ (by decide)) 31 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl
    · exact Iff.rfl
    · exact e3967
  rcases g0 with h0 | h0
  · rcases g1 with h1 | h1
    · rcases g2 with h2 | h2
      · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 607, 3967]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h1 7 (by decide)
            · exact h0 19 (by decide)
            · exact h2 31 (by decide)
            · exact h1 223 (by decide)
            · exact h0 607 (by decide)
            · exact h2 3967 (by decide)
        have sy : ∀p∈([]:List ℕ),p∈G := by simp
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask7 C hd he hm sf sg
      · have sx : ∀p∈([3, 5, 7, 19, 223, 607]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h1 7 (by decide)
            · exact h0 19 (by decide)
            · exact h1 223 (by decide)
            · exact h0 607 (by decide)
        have sy : ∀p∈([31, 3967]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl
            · exact h2 31 (by decide)
            · exact h2 3967 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask3 C hd he hm sf sg
    · rcases g2 with h2 | h2
      · have sx : ∀p∈([3, 5, 19, 31, 607, 3967]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h0 19 (by decide)
            · exact h2 31 (by decide)
            · exact h0 607 (by decide)
            · exact h2 3967 (by decide)
        have sy : ∀p∈([7, 223]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl
            · exact h1 7 (by decide)
            · exact h1 223 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask5 C hd he hm sf sg
      · have sx : ∀p∈([3, 5, 19, 607]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h0 19 (by decide)
            · exact h0 607 (by decide)
        have sy : ∀p∈([7, 31, 223, 3967]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl
            · exact h1 7 (by decide)
            · exact h2 31 (by decide)
            · exact h1 223 (by decide)
            · exact h2 3967 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask1 C hd he hm sf sg
  · rcases g1 with h1 | h1
    · rcases g2 with h2 | h2
      · have sx : ∀p∈([7, 31, 223, 3967]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl
            · exact h1 7 (by decide)
            · exact h2 31 (by decide)
            · exact h1 223 (by decide)
            · exact h2 3967 (by decide)
        have sy : ∀p∈([3, 5, 19, 607]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h0 19 (by decide)
            · exact h0 607 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask6 C hd he hm sf sg
      · have sx : ∀p∈([7, 223]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl
            · exact h1 7 (by decide)
            · exact h1 223 (by decide)
        have sy : ∀p∈([3, 5, 19, 31, 607, 3967]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h0 19 (by decide)
            · exact h2 31 (by decide)
            · exact h0 607 (by decide)
            · exact h2 3967 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask2 C hd he hm sf sg
    · rcases g2 with h2 | h2
      · have sx : ∀p∈([31, 3967]:List ℕ),p∈F := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl
            · exact h2 31 (by decide)
            · exact h2 3967 (by decide)
        have sy : ∀p∈([3, 5, 7, 19, 223, 607]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h1 7 (by decide)
            · exact h0 19 (by decide)
            · exact h1 223 (by decide)
            · exact h0 607 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask4 C hd he hm sf sg
      · have sx : ∀p∈([]:List ℕ),p∈F := by simp
        have sy : ∀p∈([3, 5, 7, 19, 31, 223, 607, 3967]:List ℕ),p∈G := by
            intro p hp
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h0 3 (by decide)
            · exact h0 5 (by decide)
            · exact h1 7 (by decide)
            · exact h0 19 (by decide)
            · exact h2 31 (by decide)
            · exact h1 223 (by decide)
            · exact h0 607 (by decide)
            · exact h2 3967 (by decide)
        obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
          (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
        exact mask0 C hd he hm sf sg

#print axioms impossible
end OMA.UnitaryForest.Base10.StableFam0
