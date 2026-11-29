import ColoredReplay
namespace OMA.UnitaryForest.Base10.C2_1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_12 {P : Finset ℕ} (E : ColorEvidence P (1740656473564763200836475/10^24) (1740656473564763200836476/10^24))
    (h : Reachable P [([528391, 263167, 16447, 3, 5, 19, 31, 991, 7927],2113565),([263167, 16447, 3, 5, 19, 31, 991, 7927],528392),([16447, 3, 5, 19, 31, 991, 7927],263168),([3, 5, 19, 31, 991, 7927],16448)]) : Reachable P [([19531, 3, 5, 19, 31, 991, 7927],19532),([3, 5, 19, 31, 991, 7927],19532)] :=
  colBlock_sound E [.low 3,
.wind 1056783 [5, 17, 29],
.wind 2113565 [5, 7, 163],
.low 3,
.wind 524287 [5, 17],
.split,
.wind 528391 [17],
.split,
.wind 1048573 [5, 17],
.split,
.wind 2097147 [5, 7, 11, 29, 163],
.low 3,
.wind 2097147 [7, 11, 29, 163],
.low 3,
.wind 1048573 [5, 17],
.low 3,
.wind 528391 [17],
.split,
.wind 1056783 [5, 11, 17, 29],
.low 3,
.wind 1056783 [5, 17, 29],
.low 3,
.wind 19531 [],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_13 {P : Finset ℕ} (E : ColorEvidence P (1740656473564763200836475/10^24) (1740656473564763200836476/10^24))
    (h : Reachable P [([19531, 3, 5, 19, 31, 991, 7927],19532),([3, 5, 19, 31, 991, 7927],19532)]) : Reachable P [([263167, 131071, 19531, 3, 5, 19, 31, 991, 7927],524288),([131071, 19531, 3, 5, 19, 31, 991, 7927],263168),([19531, 3, 5, 19, 31, 991, 7927],131072),([3, 5, 19, 31, 991, 7927],19532)] :=
  colBlock_sound E [.move 32480,
.wind 64959 [5, 7, 11],
.wind 129917 [11],
.wind 131071 [],
.split,
.wind 262143 [7, 11, 29],
.wind 263167 [],
.split,
.wind 524287 [],
.split,
.wind 528391 [107],
.split,
.wind 1048573 [5, 13, 31],
.split,
.wind 2097147 [5, 7, 11, 29],
.low 3,
.wind 2097147 [7, 11, 29],
.low 3,
.wind 1048573 [5, 13, 31],
.split,
.wind 2097147 [5, 7, 29],
.low 3,
.wind 2097147 [7, 29],
.low 3] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_14 {P : Finset ℕ} (E : ColorEvidence P (1740656473564763200836475/10^24) (1740656473564763200836476/10^24))
    (h : Reachable P [([263167, 131071, 19531, 3, 5, 19, 31, 991, 7927],524288),([131071, 19531, 3, 5, 19, 31, 991, 7927],263168),([19531, 3, 5, 19, 31, 991, 7927],131072),([3, 5, 19, 31, 991, 7927],19532)]) : Reachable P [([131071, 19531, 3, 5, 19, 31, 991, 7927],1056783),([19531, 3, 5, 19, 31, 991, 7927],131072),([3, 5, 19, 31, 991, 7927],19532)] :=
  colBlock_sound E [.wind 528391 [107],
.split,
.wind 1056783 [5, 11, 13, 29, 31],
.wind 2113565 [5, 7],
.low 3,
.wind 1056783 [5, 13, 29, 31],
.low 3,
.wind 524287 [],
.split,
.wind 528391 [],
.split,
.wind 1048573 [5, 13, 31],
.split,
.wind 2097147 [5, 7, 11, 29],
.low 3,
.wind 2097147 [7, 11, 29],
.low 3,
.wind 1048573 [5, 13, 31],
.low 3,
.wind 528391 [],
.split,
.wind 1056783 [5, 11, 13, 29, 31],
.low 3,
.wind 1056783 [5, 13, 29, 31]] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_15 {P : Finset ℕ} (E : ColorEvidence P (1740656473564763200836475/10^24) (1740656473564763200836476/10^24))
    (h : Reachable P [([131071, 19531, 3, 5, 19, 31, 991, 7927],1056783),([19531, 3, 5, 19, 31, 991, 7927],131072),([3, 5, 19, 31, 991, 7927],19532)]) : Reachable P [([131071, 3, 5, 19, 31, 991, 7927],131072),([3, 5, 19, 31, 991, 7927],131072)] :=
  colBlock_sound E [.low 3,
.wind 262143 [7, 29],
.wind 263167 [],
.split,
.wind 524287 [],
.split,
.wind 528391 [107],
.split,
.wind 1048573 [5, 31],
.low 3,
.wind 1048573 [5, 31],
.low 3,
.wind 528391 [107],
.split,
.wind 1056783 [5, 11, 29, 31],
.low 3,
.wind 1056783 [5, 29, 31],
.low 3,
.wind 524287 [],
.low 3,
.wind 39063 [7, 167],
.wind 78125 [5, 11],
.wind 131071 [7],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block_16 {P : Finset ℕ} (E : ColorEvidence P (1740656473564763200836475/10^24) (1740656473564763200836476/10^24))
    (h : Reachable P [([131071, 3, 5, 19, 31, 991, 7927],131072),([3, 5, 19, 31, 991, 7927],131072)]) : Reachable P [] :=
  colBlock_sound E [.wind 262143 [7, 11, 29, 317],
.low 3,
.wind 262143 [7, 29, 317],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10.C2_1
