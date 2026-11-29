import Base10Band27
namespace OMA.UnitaryForest.Base10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem band27_upper : ∀ r∈band27, (2^((257^r.1).log2+1))*10^24<(r.2+1)*257^r.1 := by decide +kernel
end OMA.UnitaryForest.Base10
