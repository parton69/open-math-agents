import ColoredReplay
namespace OMA.UnitaryForest.Base10.C3_1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_12 {P : Finset ℕ} (E : ColorEvidence P (1148813221382906951198596/10^24) (1148813221382906951198597/10^24))
    (h : Reachable P [([528391, 263167, 228223, 7, 223, 1783, 8191],1048447),([263167, 228223, 7, 223, 1783, 8191],528392),([228223, 7, 223, 1783, 8191],263168),([7, 223, 1783, 8191],228224)]) : Reachable P [([524221, 263167, 262111, 7, 223, 1783, 8191],1056783),([263167, 262111, 7, 223, 1783, 8191],524222),([262111, 7, 223, 1783, 8191],263168),([7, 223, 1783, 8191],262112)] :=
  colBlock_sound E [.low 3,
.wind 1048447 [],
.low 3,
.wind 524287 [5],
.low 3,
.wind 262111 [],
.split,
.wind 263167 [],
.split,
.wind 524221 [5],
.split,
.wind 524287 [],
.split,
.wind 528391 [107],
.split,
.wind 1048573 [5, 17],
.low 3,
.wind 1048573 [5, 17],
.low 3,
.wind 528391 [107],
.split,
.wind 1056783 [5, 11, 17, 29],
.low 3,
.wind 1056783 [5, 17, 29]] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_13 {P : Finset ℕ} (E : ColorEvidence P (1148813221382906951198596/10^24) (1148813221382906951198597/10^24))
    (h : Reachable P [([524221, 263167, 262111, 7, 223, 1783, 8191],1056783),([263167, 262111, 7, 223, 1783, 8191],524222),([262111, 7, 223, 1783, 8191],263168),([7, 223, 1783, 8191],262112)]) : Reachable P [] :=
  colBlock_sound E [.low 3,
.wind 524287 [],
.split,
.wind 528391 [107],
.split,
.wind 1048573 [5],
.low 3,
.wind 1048573 [5],
.low 3,
.wind 528391 [107],
.split,
.wind 1056783 [5, 11, 29],
.low 3,
.wind 1056783 [5, 29],
.low 3,
.wind 524221 [5],
.low 3,
.wind 263167 [],
.split,
.wind 524287 [5],
.low 3,
.wind 524287 [5],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10.C3_1
