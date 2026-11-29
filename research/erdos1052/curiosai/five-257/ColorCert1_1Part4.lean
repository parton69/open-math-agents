import ColoredReplay
namespace OMA.UnitaryForest.Base10.C1_1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_48 {P : Finset ℕ} (E : ColorEvidence P (1185208313872379472365992/10^24) (1185208313872379472365993/10^24))
    (h : Reachable P [([131071, 16447, 7, 31, 223],253951),([16447, 7, 31, 223],131072),([7, 31, 223],16448)]) : Reachable P [] :=
  colBlock_sound E [.low 3,
.wind 253951 [5, 7],
.low 3,
.wind 32895 [7, 11, 17],
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3,
.wind 126975 [5, 11],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10.C1_1
