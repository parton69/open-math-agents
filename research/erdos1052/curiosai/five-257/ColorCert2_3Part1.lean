import ColoredReplay
namespace OMA.UnitaryForest.Base10.C2_3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_12 {P : Finset ℕ} (E : ColorEvidence P (1684471012846025737550558/10^24) (1684471012846025737550559/10^24))
    (h : Reachable P [([263167, 131071, 19531, 16447, 3, 5, 19],524287),([131071, 19531, 16447, 3, 5, 19],263168),([19531, 16447, 3, 5, 19],131072),([16447, 3, 5, 19],19532),([3, 5, 19],16448)]) : Reachable P [([16447, 3, 5, 19],78125),([3, 5, 19],16448)] :=
  colBlock_sound E [.split,
.wind 528391 [17, 107],
.split,
.wind 1048573 [13, 31],
.low 3,
.wind 1048573 [13, 31],
.low 3,
.wind 528391 [17, 107],
.split,
.wind 1056783 [11, 13, 29, 31],
.low 3,
.wind 1056783 [13, 29, 31],
.low 3,
.wind 524287 [],
.low 3,
.wind 262143 [5, 7],
.wind 263167 [],
.split,
.wind 524287 [],
.low 3,
.wind 524287 [],
.low 3,
.wind 39063 [7, 167],
.wind 78125 [11]] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_13 {P : Finset ℕ} (E : ColorEvidence P (1684471012846025737550558/10^24) (1684471012846025737550559/10^24))
    (h : Reachable P [([16447, 3, 5, 19],78125),([3, 5, 19],16448)]) : Reachable P [] :=
  colBlock_sound E [.wind 131071 [7],
.split,
.wind 262143 [5, 7, 11, 317],
.low 3,
.wind 262143 [5, 7, 317],
.low 3,
.wind 19531 [],
.split,
.wind 39063 [7, 11],
.wind 78125 [11],
.wind 131071 [],
.split,
.wind 262143 [7, 11],
.low 3,
.wind 262143 [7],
.low 3,
.wind 39063 [7, 167],
.wind 78125 [11],
.wind 131071 [7],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10.C2_3
