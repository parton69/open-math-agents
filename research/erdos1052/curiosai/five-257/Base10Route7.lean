import Base10Routing
namespace OMA.UnitaryForest.Base10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_56 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223],19531),([8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223],16448),([4111, 3967, 1783, 3, 5, 7, 19, 31, 223],8192),([3967, 1783, 3, 5, 7, 19, 31, 223],4112),([1783, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],1784)]) : Reachable P [([4111, 3967, 1783, 3, 5, 7, 19, 31, 223],8222),([3967, 1783, 3, 5, 7, 19, 31, 223],4112),([1783, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],1784)] :=
  colBlock_sound E [.split,
.wind 32887 [5, 7],
.low 2,
.wind 32887 [5, 7],
.low 2,
.wind 19531 [],
.split,
.wind 32887 [5, 7],
.low 2,
.wind 32887 [5, 7],
.low 2,
.wind 8221 [],
.split,
.wind 16443 [17, 41, 71],
.wind 16447 [],
.split,
.wind 19531 [],
.split,
.wind 39063 [5, 7, 11],
.low 2,
.wind 39063 [5, 7, 167],
.low 2,
.wind 19531 [],
.low 2] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_57 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([4111, 3967, 1783, 3, 5, 7, 19, 31, 223],8222),([3967, 1783, 3, 5, 7, 19, 31, 223],4112),([1783, 3, 5, 7, 19, 31, 223],3968),([3, 5, 7, 19, 31, 223],1784)]) : Reachable P [([16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223],16382),([8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223],16382),([8191, 4111, 1783, 3, 5, 7, 19, 31, 223],8222),([4111, 1783, 3, 5, 7, 19, 31, 223],8192),([1783, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],1784)] :=
  colBlock_sound E [.wind 16443 [17, 71],
.low 2,
.wind 7933 [2],
.split,
.wind 8191 [],
.split,
.wind 16381 [5, 17, 71],
.low 2,
.wind 16383 [5, 17, 71],
.low 2,
.wind 8191 [],
.split,
.wind 16381 [17, 71],
.low 2,
.wind 16383 [17, 71],
.low 2,
.wind 4111 [],
.split,
.wind 8191 [2, 7],
.split,
.wind 8221 [],
.split,
.wind 16381 [17, 59, 71],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_58 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223],16382),([8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223],16382),([8191, 4111, 1783, 3, 5, 7, 19, 31, 223],8222),([4111, 1783, 3, 5, 7, 19, 31, 223],8192),([1783, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],1784)]) : Reachable P [([8221, 4111, 1783, 3, 5, 7, 19, 31, 223],8222),([4111, 1783, 3, 5, 7, 19, 31, 223],8222),([1783, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],1784)] :=
  colBlock_sound E [.wind 16447 [41],
.split,
.wind 19531 [47],
.split,
.wind 39063 [7, 11, 181],
.low 2,
.wind 39063 [7, 11, 167, 181],
.low 2,
.wind 19531 [47],
.low 2,
.wind 16447 [41],
.split,
.wind 19531 [47],
.split,
.wind 39063 [7, 11],
.low 2,
.wind 39063 [7, 11, 167],
.low 2,
.wind 19531 [47],
.low 2,
.wind 16381 [17, 59, 71],
.low 2,
.wind 8221 [],
.split] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_59 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([8221, 4111, 1783, 3, 5, 7, 19, 31, 223],8222),([4111, 1783, 3, 5, 7, 19, 31, 223],8222),([1783, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],1784)]) : Reachable P [([8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223],16381),([7933, 4111, 3967, 3, 5, 7, 19, 31, 223],8192),([4111, 3967, 3, 5, 7, 19, 31, 223],7934),([3967, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],3968)] :=
  colBlock_sound E [.wind 16443 [17, 41, 59, 71],
.low 2,
.wind 16443 [17, 59, 71],
.low 2,
.wind 8191 [2, 7],
.split,
.wind 16381 [17, 59, 71],
.low 2,
.wind 16383 [17, 59, 71],
.low 2,
.wind 3567 [11, 23],
.wind 3967 [],
.split,
.wind 4111 [],
.split,
.wind 7933 [2, 5],
.split,
.wind 8191 [],
.split,
.wind 8221 [],
.split,
.wind 16381 [5, 37, 71],
.low 2,
.wind 16381 [5, 37, 71]] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_60 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223],16381),([7933, 4111, 3967, 3, 5, 7, 19, 31, 223],8192),([4111, 3967, 3, 5, 7, 19, 31, 223],7934),([3967, 3, 5, 7, 19, 31, 223],4112),([3, 5, 7, 19, 31, 223],3968)]) : Reachable P [([3, 5, 7, 19, 31, 223],4111)] :=
  colBlock_sound E [.low 2,
.wind 8221 [],
.split,
.wind 16443 [5, 37, 41, 71],
.low 2,
.wind 16443 [5, 37, 71],
.low 2,
.wind 8191 [],
.split,
.wind 8221 [],
.split,
.wind 16381 [37, 71],
.low 2,
.wind 16381 [37, 71],
.low 2,
.wind 8221 [],
.split,
.wind 16443 [37, 41, 71],
.low 2,
.wind 16443 [37, 71],
.low 2,
.wind 7933 [2, 5],
.low 2,
.wind 4111 []] _ _ (by decide +kernel) h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem route_61 {P : Finset ℕ} (E : ColorEvidence P (2/K) 2) (denied : ¬Routed (·∈P))
    (h : Reachable P [([3, 5, 7, 19, 31, 223],4111)]) : Reachable P [] :=
  colBlock_sound E [.split,
.wind 8191 [2, 5, 7],
.split,
.wind 8221 [],
.split,
.wind 16381 [5, 37, 59, 71],
.low 2,
.wind 16381 [5, 37, 59, 71],
.low 2,
.wind 8221 [],
.split,
.wind 16443 [5, 37, 41, 59, 71],
.low 2,
.wind 16443 [5, 37, 59, 71],
.low 2,
.wind 8191 [2, 5, 7],
.low 2] _ _ (by decide +kernel) h
end OMA.UnitaryForest.Base10
