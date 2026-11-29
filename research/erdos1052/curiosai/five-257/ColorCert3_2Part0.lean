import ColoredReplay
namespace OMA.UnitaryForest.Base10.C3_2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_0 {P : Finset ℕ} (E : ColorEvidence P (1033354958494541392475418/10^24) (1033354958494541495810915/10^24))
    (h : Reachable P [([31, 991],6199)]) : Reachable P [] :=
  colBlock_sound E [.move 18699,
.wind 37397 [7, 19],
.wind 74793 [11],
.wind 131071 [7],
.split,
.wind 262143 [2, 7, 11],
.wind 263167 [],
.split,
.wind 524287 [67],
.low 3,
.wind 524287 [67],
.low 3,
.wind 262143 [2, 7],
.wind 263167 [],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10.C3_2
