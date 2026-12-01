#!/usr/bin/env bash
set -euo pipefail
research_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd "$research_dir/lean"
mkdir -p "$research_dir/verification-continuation" .lake/build/lib/lean
lake build PrimeCoreAbundance
for module in OddDyadicScales TransitionDyadicScales AsymptoticCubic AsymptoticSharpness NearCubeSuccessor NearCubeSpacing DyadicPairPolynomial DyadicPairPolynomialBridge ThinShiftDensity DensityOneReduction UniformDensityOne CubicDistinctRoots IntegerCubicRoots CubicPowerFinitenessBridge; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -j1 -M4500 \
    -o ".lake/build/lib/lean/$module.olean" "$module.lean" \
    | tee "$research_dir/verification-continuation/$module.log"
  python3 "$research_dir/check_axioms.py" "$research_dir/verification-continuation/$module.log"
done
