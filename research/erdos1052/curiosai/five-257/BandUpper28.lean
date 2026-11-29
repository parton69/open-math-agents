import Base10Band28
namespace OMA.UnitaryForest.Base10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem band28_upper : ∀ r∈band28, (2^((257^r.1).log2+1))*10^24<(r.2+1)*257^r.1 := by decide +kernel
end OMA.UnitaryForest.Base10
