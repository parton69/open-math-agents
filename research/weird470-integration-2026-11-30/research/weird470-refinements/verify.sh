#!/usr/bin/env bash
set -euo pipefail
research_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd "$research_dir/lean"
mkdir -p "$research_dir/verification"
modules=(IannucciBound GeneralAbundance Stability SmallOffset PrimeFourGap Construction ResidueFamily ExponentProgressions GeneralProgressions ImprovedAbundance DyadicFamily DyadicPrimes DyadicGeneral SharperAbundance SharperStability SharpModelMaximum OptimalMonotonicity OptimalPositive OptimalNegative OptimalAbundance OptimalStability OptimalEquality OptimalEqualityStability PrimeCoreAbundance UnitConstantSharpness SquareRootAbundance SquareRootExample SquareRootSharpness MelfiBase PrimeGapImproved)
for module in "${modules[@]}"; do
  lake build "$module"
done
# Certificate modules are checked sequentially to bound peak memory.
python3 "$research_dir/computation/odd/check_modules.py" --project-directory "$research_dir/lean" --memory 4500
for module in OddBoundary17 OddCofactorBound OddBoundary19; do
  lake env lean -j1 -M3000 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/$module.olean" "$module.lean"
done
# The final classification depends on both independently checked boundary modules.
python3 "$research_dir/computation/odd_seventeen/check_modules.py" --project-directory "$research_dir/lean" --memory 7000
# Resolve the dependency path once so the final combined audit does not keep
# a Lake process resident beside Lean's large imported environment.
research_lean_path="$(lake env printenv LEAN_PATH)"
for audit in Audit*.lean; do
  audit_name="${audit%.lean}"
  LEAN_PATH="$research_lean_path" lean -j1 -M7500 -DautoImplicit=false -DrelaxedAutoImplicit=false "$audit" | tee "$research_dir/verification/$audit_name.log"
  python3 "$research_dir/check_axioms.py" "$research_dir/verification/$audit_name.log"
done
