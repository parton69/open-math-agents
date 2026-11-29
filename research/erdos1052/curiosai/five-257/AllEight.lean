import Boundary

/-! The boundary exclusion holds for every simple support, without a prescribed odd divisor. -/
namespace OMA.UnitaryForest
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem eight_impossible_all {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : Even (n.factorization 257)) : padicValNat 2 n≠8 := by
  intro h8
  obtain ⟨C,hlo,hhi⟩ := prepare_small hn hs h8.symm (eight_dvd_even hn hs he)
  have helig : ∀ p∈simple n 257, (fun p => p != 2 && p != 257) p=true := by
    intro p hp
    have hz : p≠257 := by simpa using (Finset.mem_filter.mp hp).2
    simp [(C.primes _ hp).2,hz]
  let tree : Small := (.wind 3 [] (.split (.wind 5 [] (.split (.wind 7 [] (.split (.move 12 (.wind 13 [] (.split (.move 86 (.wind 103 [] (.split (.move 515 (.wind 823 [3] (.split (.move 1371 (.wind 2741 [3, 5, 7, 23] (.wind 4111 [3] .stop))) (.wind 1279 [3, 13] (.split (.wind 2557 [3, 23] .stop) (.wind 2559 [3, 23, 29] .stop)))))) (.wind 127 [] (.split (.move 266 (.wind 531 [3, 5, 7, 11] (.wind 1039 [2, 3, 5, 13] .stop))) (.wind 255 [3] (.wind 509 [2, 3, 5, 7, 11] .stop))))))) (.wind 19 [3] (.split (.move 29 (.wind 31 [] (.split (.move 374 (.wind 433 [] (.split (.move 2742 (.wind 3463 [] (.split (.move 13159 .stop) (.wind 4111 [3] (.split (.move 8231 .stop) (.wind 8191 [2, 3] .stop)))))) (.wind 607 [3, 7] (.split (.move 975 (.wind 991 [] (.split (.move 59306 .stop) (.wind 1213 [3, 13] (.split (.move 4966 .stop) (.wind 2427 [3, 5, 23, 29] .stop)))))) (.wind 991 [3, 5] (.split (.wind 1063 [3, 13] (.split (.move 1384 .stop) (.wind 2127 [3, 7, 23, 29] .stop))) (.wind 1063 [3, 13] (.split (.wind 2127 [3, 5, 23] .stop) (.wind 2127 [3, 5, 11, 23, 29] .stop)))))))))) (.wind 37 [] (.split (.move 129 (.wind 223 [3] (.split (.move 305 (.wind 609 [3, 5, 7] (.wind 1217 [3, 7, 13] .stop))) (.wind 447 [2, 3, 5] .stop)))) (.wind 75 [3, 5] (.wind 127 [3] .stop))))))) (.wind 31 [3] (.split (.wind 61 [3, 5, 17] (.split (.wind 79 [3] (.split .stop .stop)) (.wind 79 [3] .stop))) (.wind 63 [3, 5, 17] .stop)))))))) (.wind 15 [3] (.wind 19 [3] (.split (.wind 31 [] .stop) (.wind 31 [] .stop)))))) (.wind 7 [] (.split (.wind 11 [] (.split (.wind 13 [] (.split (.wind 27 [3, 5] (.wind 31 [] (.split (.wind 43 [] .stop) (.wind 43 [] .stop)))) (.wind 27 [3] (.wind 31 [3] .stop)))) (.wind 13 [] (.split (.wind 23 [3] (.split (.wind 31 [5] .stop) (.wind 31 [5] .stop))) (.wind 23 [3, 5] .stop))))) (.wind 11 [] (.split (.wind 23 [3] .stop) (.wind 23 [3] .stop))))))) (.wind 7 [] (.split (.wind 13 [] .stop) (.wind 15 [] .stop)))))
  apply small_sound C (small_card hn hs h8) (by norm_num [smallK]) hlo hhi helig
    tree [] 2 (by decide +kernel)
  refine ⟨by simp,by decide,fun q hq hsmall => ?_⟩
  have := (C.primes _ hq).1.two_le
  omega

#print axioms eight_impossible_all
end OMA.UnitaryForest
