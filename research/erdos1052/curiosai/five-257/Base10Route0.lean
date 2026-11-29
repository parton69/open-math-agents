import Base10Routing
namespace OMA.UnitaryForest.Base10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_0 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([3, 5, 7, 19, 31, 223],2)]) : Reachable P [([3967, 607, 3, 5, 7, 19, 31, 223],3968),([607, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],608)] :=
  colBlock_sound E [.move 477,
.wind 607 [7],
.split,
.move 2223,
.wind 3967 [],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_1 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([3967, 607, 3, 5, 7, 19, 31, 223],3968),([607, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([607, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],608)] :=
  drop_routed denied (by decide) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_2 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([607, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([4111, 607, 3, 5, 7, 19, 31, 223],4112),([607, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],608)] :=
  colBlock_sound E [.wind 4111 [],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_3 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([4111, 607, 3, 5, 7, 19, 31, 223],4112),([607, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([607, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],608)] :=
  drop_routed denied (by decide) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_4 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([607, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([63487, 19423, 16447, 16381, 8191, 607, 3, 5, 7, 19, 31, 223],155384),([19423, 16447, 16381, 8191, 607, 3, 5, 7, 19, 31, 223],63488),([16447, 16381, 8191, 607, 3, 5, 7, 19, 31, 223],19424),([16381, 8191, 607, 3, 5, 7, 19, 31, 223],16448),([8191, 607, 3, 5, 7, 19, 31, 223],16382),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)] :=
  colBlock_sound E [.wind 8191 [5, 7],
.split,
.wind 16381 [5, 59],
.split,
.wind 16447 [],
.split,
.wind 19423 [],
.split,
.wind 38847 [5, 7, 11, 17, 181],
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.wind 131071 [7],
.split,
.wind 155383 [5, 7],
.split,
.wind 263167 [7, 11],
.low 3,
.wind 263167 [7, 11],
.low 3,
.wind 155383 [5, 7],
.split,
.wind 263167 [7],
.low 3] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_5 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([63487, 19423, 16447, 16381, 8191, 607, 3, 5, 7, 19, 31, 223],155384),([19423, 16447, 16381, 8191, 607, 3, 5, 7, 19, 31, 223],63488),([16447, 16381, 8191, 607, 3, 5, 7, 19, 31, 223],19424),([16381, 8191, 607, 3, 5, 7, 19, 31, 223],16448),([8191, 607, 3, 5, 7, 19, 31, 223],16382),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([16381, 8191, 607, 3, 5, 7, 19, 31, 223],16448),([8191, 607, 3, 5, 7, 19, 31, 223],16382),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)] :=
  colBlock_sound E [.wind 263167 [7],
.low 3,
.wind 126975 [5, 11],
.wind 131071 [7, 19],
.split,
.wind 155383 [5, 7],
.split,
.wind 253951 [5, 7],
.low 3,
.wind 253951 [5, 7],
.low 3,
.wind 155383 [5, 7],
.low 3,
.wind 37633 [7, 11, 17, 181],
.split,
.wind 75267 [5, 11],
.wind 131071 [5, 7],
.low 3,
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3,
.wind 126975 [5, 11],
.low 3] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_6 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([16381, 8191, 607, 3, 5, 7, 19, 31, 223],16448),([8191, 607, 3, 5, 7, 19, 31, 223],16382),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([19423, 16447, 8191, 607, 3, 5, 7, 19, 31, 223],38847),([16447, 8191, 607, 3, 5, 7, 19, 31, 223],19424),([8191, 607, 3, 5, 7, 19, 31, 223],16448),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)] :=
  colBlock_sound E [.wind 19423 [],
.split,
.wind 38847 [5, 7, 11, 17, 181],
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3,
.wind 126975 [5, 11],
.low 3,
.wind 37633 [7, 11, 17, 181],
.split,
.wind 75267 [5, 11],
.low 3,
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3,
.wind 126975 [5, 11],
.low 3,
.wind 16447 [],
.split,
.wind 19423 [],
.split,
.wind 38847 [5, 7, 11, 17]] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_7 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([19423, 16447, 8191, 607, 3, 5, 7, 19, 31, 223],38847),([16447, 8191, 607, 3, 5, 7, 19, 31, 223],19424),([8191, 607, 3, 5, 7, 19, 31, 223],16448),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)]) : Reachable P [([19423, 8191, 607, 3, 5, 7, 19, 31, 223],63488),([8191, 607, 3, 5, 7, 19, 31, 223],19424),([607, 3, 5, 7, 19, 31, 223],8192),([3, 5, 7, 19, 31, 223],608)] :=
  colBlock_sound E [.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3,
.wind 126975 [5, 7, 11],
.low 3,
.wind 37633 [7, 11, 17],
.split,
.wind 75267 [5, 7, 11],
.wind 131071 [5],
.low 3,
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3,
.wind 126975 [5, 7, 11],
.low 3,
.wind 19423 [],
.split,
.wind 38847 [5, 7, 11, 17],
.wind 63487 [5, 29],
.split,
.wind 126975 [5, 7, 11],
.low 3] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10
