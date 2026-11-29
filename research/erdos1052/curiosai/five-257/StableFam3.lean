import StableFam3Mask0
import StableFam3Mask1
import StableFam3Mask2
import StableFam3Mask3
import StableFam3Mask4
import StableFam3Mask5
import StableFam3Mask6
import StableFam3Mask7
import StableFam3Mask8
import StableFam3Mask9
import StableFam3Mask10
import StableFam3Mask11
import StableFam3Mask12
import StableFam3Mask13
import StableFam3Mask14
import StableFam3Mask15
import StableFam3Mask16
import StableFam3Mask17
import StableFam3Mask18
import StableFam3Mask19
import StableFam3Mask20
import StableFam3Mask21
import StableFam3Mask22
import StableFam3Mask23
import StableFam3Mask24
import StableFam3Mask25
import StableFam3Mask26
import StableFam3Mask27
import StableFam3Mask28
import StableFam3Mask29
import StableFam3Mask30
import StableFam3Mask31

namespace OMA.UnitaryForest.Base10.StableFam3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem impossible {P F G : Finset ℕ} (C : StableConfig P F G) {d : ℕ} (hd : 1≤d) (he : d≤1024)
    (hm : U d ≤ mass F ∧ mass F ≤ Uinf d) (known : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111, 8191]:List ℕ),p∈P) : False := by
  have gap := C.gap known (by decide) (by decide +kernel : jumpOk [3, 5, 7, 19, 31, 223, 991, 1783, 4111, 8191] 6199=true)
  have g0 : (∀p∈[3, 5, 19],p∈F) ∨ (∀p∈[3, 5, 19],p∈G) := by
    apply C.monochromatic (r:=3) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e5 := C.same 5 (known _ (by decide)) 3 (known _ (by decide)) (by decide)
    have e19 := C.same 19 (known _ (by decide)) 5 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl|rfl
    · exact Iff.rfl
    · exact e5
    · exact (e19).trans e5
  have g1 : (∀p∈[7, 223, 1783],p∈F) ∨ (∀p∈[7, 223, 1783],p∈G) := by
    apply C.monochromatic (r:=7) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e223 := C.same 223 (known _ (by decide)) 7 (known _ (by decide)) (by decide)
    have e1783 := C.same 1783 (known _ (by decide)) 223 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl|rfl
    · exact Iff.rfl
    · exact e223
    · exact (e1783).trans e223
  have g2 : (∀p∈[31, 991],p∈F) ∨ (∀p∈[31, 991],p∈G) := by
    apply C.monochromatic (r:=31) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    have e991 := C.same 991 (known _ (by decide)) 31 (known _ (by decide)) (by decide)
    rcases hp with rfl|rfl
    · exact Iff.rfl
    · exact e991
  have g3 : (∀p∈[4111],p∈F) ∨ (∀p∈[4111],p∈G) := by
    apply C.monochromatic (r:=4111) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact Iff.rfl
  have g4 : (∀p∈[8191],p∈F) ∨ (∀p∈[8191],p∈G) := by
    apply C.monochromatic (r:=8191) (fun p hp => known p (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      omega))
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact Iff.rfl
  rcases g0 with h0 | h0
  · rcases g1 with h1 | h1
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([]:List ℕ),p∈G := by simp
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask31 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask15 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask23 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
            have sy : ∀p∈([4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask7 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 7, 19, 223, 1783, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([31, 991]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask27 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 7, 19, 223, 1783, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([31, 991, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask11 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 7, 19, 223, 1783, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([31, 991, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask19 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 7, 19, 223, 1783]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
            have sy : ∀p∈([31, 991, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask3 C hd he hm sf sg
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 19, 31, 991, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([7, 223, 1783]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask29 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 19, 31, 991, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([7, 223, 1783, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask13 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 19, 31, 991, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([7, 223, 1783, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask21 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 19, 31, 991]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
            have sy : ∀p∈([7, 223, 1783, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask5 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 19, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([7, 31, 223, 991, 1783]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask25 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 19, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([7, 31, 223, 991, 1783, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask9 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([3, 5, 19, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([7, 31, 223, 991, 1783, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask17 C hd he hm sf sg
          · have sx : ∀p∈([3, 5, 19]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
            have sy : ∀p∈([7, 31, 223, 991, 1783, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask1 C hd he hm sf sg
  · rcases g1 with h1 | h1
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([7, 31, 223, 991, 1783, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 19]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask30 C hd he hm sf sg
          · have sx : ∀p∈([7, 31, 223, 991, 1783, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([3, 5, 19, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask14 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([7, 31, 223, 991, 1783, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 19, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask22 C hd he hm sf sg
          · have sx : ∀p∈([7, 31, 223, 991, 1783]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
            have sy : ∀p∈([3, 5, 19, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask6 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([7, 223, 1783, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 19, 31, 991]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask26 C hd he hm sf sg
          · have sx : ∀p∈([7, 223, 1783, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([3, 5, 19, 31, 991, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask10 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([7, 223, 1783, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 19, 31, 991, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask18 C hd he hm sf sg
          · have sx : ∀p∈([7, 223, 1783]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h1 7 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
            have sy : ∀p∈([3, 5, 19, 31, 991, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask2 C hd he hm sf sg
    · rcases g2 with h2 | h2
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([31, 991, 4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 223, 1783]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask28 C hd he hm sf sg
          · have sx : ∀p∈([31, 991, 4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h3 4111 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 223, 1783, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask12 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([31, 991, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 223, 1783, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask20 C hd he hm sf sg
          · have sx : ∀p∈([31, 991]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl
                · exact h2 31 (by decide)
                · exact h2 991 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 223, 1783, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h1 223 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask4 C hd he hm sf sg
      · rcases g3 with h3 | h3
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([4111, 8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask24 C hd he hm sf sg
          · have sx : ∀p∈([4111]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl
                · exact h3 4111 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask8 C hd he hm sf sg
        · rcases g4 with h4 | h4
          · have sx : ∀p∈([8191]:List ℕ),p∈F := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl
                · exact h4 8191 (by decide)
            have sy : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask16 C hd he hm sf sg
          · have sx : ∀p∈([]:List ℕ),p∈F := by simp
            have sy : ∀p∈([3, 5, 7, 19, 31, 223, 991, 1783, 4111, 8191]:List ℕ),p∈G := by
                intro p hp
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h0 3 (by decide)
                · exact h0 5 (by decide)
                · exact h1 7 (by decide)
                · exact h0 19 (by decide)
                · exact h2 31 (by decide)
                · exact h1 223 (by decide)
                · exact h2 991 (by decide)
                · exact h1 1783 (by decide)
                · exact h3 4111 (by decide)
                · exact h4 8191 (by decide)
            obtain ⟨sf,sg⟩ := C.split_st gap sx sy (by decide) (by decide)
              (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢;omega)
            exact mask0 C hd he hm sf sg

#print axioms impossible
end OMA.UnitaryForest.Base10.StableFam3
