import ColoredReplay
namespace OMA.UnitaryForest.Base10.C1_4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_12 {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24))
    (h : Reachable P [([1019713, 528391, 524287, 263167, 131071, 16447, 31],1019714),([528391, 524287, 263167, 131071, 16447, 31],1019714),([524287, 263167, 131071, 16447, 31],528392),([263167, 131071, 16447, 31],524288),([131071, 16447, 31],263168),([16447, 31],131072),([31],16448)]) : Reachable P [([263167, 131071, 16447, 31],528392),([131071, 16447, 31],263168),([16447, 31],131072),([31],16448)] :=
  colBlock_sound E [.wind 1048573 [13],
.split,
.wind 2097147 [5, 11, 29],
.low 3,
.wind 2097147 [5, 11, 29],
.low 3,
.wind 1048573 [13],
.split,
.wind 2097147 [5, 11, 29, 37],
.low 3,
.wind 2097147 [11, 29, 37],
.low 3,
.wind 1019713 [13],
.split,
.low 3,
.wind 1048573 [13],
.low 3,
.wind 528391 [17, 107],
.split,
.wind 1019713 [13],
.split,
.low 3,
.wind 2039427 [11, 13, 29],
.low 3] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_13 {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24))
    (h : Reachable P [([263167, 131071, 16447, 31],528392),([131071, 16447, 31],263168),([16447, 31],131072),([31],16448)]) : Reachable P [([524287, 507901, 263167, 253951, 16447, 31],524288),([507901, 263167, 253951, 16447, 31],524288),([263167, 253951, 16447, 31],507902),([253951, 16447, 31],263168),([16447, 31],253952),([31],16448)] :=
  colBlock_sound E [.wind 1019713 [13],
.low 3,
.wind 524287 [7],
.split,
.wind 528391 [17],
.split,
.wind 1019713 [13],
.low 3,
.wind 1019713 [13],
.low 3,
.wind 528391 [17],
.split,
.wind 1019713 [13],
.low 3,
.wind 1019713 [13],
.low 3,
.wind 253951 [5, 7],
.split,
.wind 263167 [],
.split,
.wind 507901 [],
.split,
.wind 524287 [],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_14 {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24))
    (h : Reachable P [([524287, 507901, 263167, 253951, 16447, 31],524288),([507901, 263167, 253951, 16447, 31],524288),([263167, 253951, 16447, 31],507902),([253951, 16447, 31],263168),([16447, 31],253952),([31],16448)]) : Reachable P [([263167, 253951, 16447, 31],528392),([253951, 16447, 31],263168),([16447, 31],253952),([31],16448)] :=
  colBlock_sound E [.wind 528391 [17, 107],
.split,
.wind 1048573 [17],
.low 3,
.wind 1048573 [17],
.low 3,
.wind 528391 [17, 107],
.split,
.wind 1056783 [11, 17, 29],
.low 3,
.wind 1056783 [17, 29],
.low 3,
.wind 524287 [],
.split,
.wind 528391 [17, 107],
.split,
.wind 1048573 [],
.low 3,
.wind 1048573 [],
.low 3,
.wind 528391 [17, 107],
.split,
.wind 1056783 [11, 29],
.low 3] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_15 {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24))
    (h : Reachable P [([263167, 253951, 16447, 31],528392),([253951, 16447, 31],263168),([16447, 31],253952),([31],16448)]) : Reachable P [([524287, 263167, 16447, 31],524288),([263167, 16447, 31],524288),([16447, 31],263168),([31],16448)] :=
  colBlock_sound E [.wind 1056783 [29],
.low 3,
.wind 507901 [],
.split,
.wind 524287 [],
.split,
.wind 528391 [17],
.split,
.wind 1048573 [17],
.low 3,
.wind 1048573 [17],
.low 3,
.wind 528391 [17],
.split,
.wind 1056783 [11, 17, 29],
.low 3,
.wind 1056783 [17, 29],
.low 3,
.wind 524287 [],
.low 3,
.wind 263167 [],
.split,
.wind 524287 [7],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_16 {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24))
    (h : Reachable P [([524287, 263167, 16447, 31],524288),([263167, 16447, 31],524288),([16447, 31],263168),([31],16448)]) : Reachable P [([31],63488)] :=
  colBlock_sound E [.wind 528391 [17, 107],
.split,
.wind 1019713 [13],
.low 3,
.wind 1019713 [13],
.low 3,
.wind 528391 [17, 107],
.split,
.wind 1019713 [13],
.low 3,
.wind 1019713 [13],
.low 3,
.wind 524287 [7],
.low 3,
.wind 32895 [7, 11],
.wind 63487 [],
.split,
.wind 126975 [7, 11],
.wind 131071 [],
.split,
.wind 262143 [7, 11],
.low 3,
.wind 262143 [7],
.low 3] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_17 {P : Finset ℕ} (E : ColorEvidence P (1032356971672972505015282/10^24) (1032356971672972505015283/10^24))
    (h : Reachable P [([31],63488)]) : Reachable P [] :=
  colBlock_sound E [.wind 126975 [11],
.wind 131071 [19],
.split,
.wind 253951 [7],
.low 3,
.wind 253951 [7],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10.C1_4
