#!/usr/bin/env bash
# Usage: bash build-overlay.sh /path/to/PeTe/APSS-Lean
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$1"
# Build the pinned, unmodified baseline (including B and C).
lake build APSSFormalization APSS_TheoremAFiniteComplete APSS_PittQOne APSS_TheoremAInfinityOne
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cp "$root"/*.lean "$out/"
lake env bash -c '
  set -e
  dir="$1"; shift
  export LEAN_PATH="$dir:$LEAN_PATH"
  for mod in "$@"; do
    lean -R "$dir" -o "$dir/$mod.olean" "$dir/$mod.lean"
  done
' _ "$out" APSS_TheoremASharpnessArithmetic APSS_TheoremASparseLaw APSS_TheoremASharpnessMatrices APSS_TheoremASharpnessOperator APSS_TheoremASharpnessExpectation APSS_TheoremASharpnessAssembly APSS_TheoremASharpnessQOne APSS_TheoremASharpnessInfinity APSS_TheoremASharpnessCorner APSS_PittExpectation APSS_PittOperator APSS_ProbabilisticPittComplete APSS_PittOperatorInput APSS_PittCLM APSS_PittGaussianDiagonalFinite APSS_PittGaussianCounterexampleDirect APSS_PittGaussianCompact APSS_PittGaussianIff APSS_PittSharpnessEmbedding APSS_PittSharpnessSign APSS_PittSharpnessTests APSS_PittSharpnessProbability APSS_PittSharpness APSS_ClassicalPittBlock APSS_PittCompactProjections APSS_ClassicalPittSelect APSS_ClassicalPittSelectProjection APSS_PittCompactSelection APSS_ClassicalPitt APSS_PittCompactBridge APSS_PittTheoremDCompact APSS_TheoremAInfinityUpper APSSV115Verified
