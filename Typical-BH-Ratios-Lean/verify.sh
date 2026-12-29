#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 prepare.py
lake update
lake exe cache get
lake build GeometricBrascampLieb.RankOneInequality
mkdir -p .lake/build/lib/lean
for module in Slepian Ratios SlepianCov Applications Translation Moments Packing Threshold MeasureBound LargeNumbers Comparison Mills Independent RadialLaw Evaluation Large TheoremB SharpA CasesA SmallEvent FiberA PairA ProductA JoinLaw SplitA TheoremA Full Height RootE FixedRoot ScaleC FullLimits SupportMoments GrowthC CoordC MomentC TiltC PowerC QuotientC TransferC NumeratorC MetricC IsometryC ProcessLp TorusC PhaseC MaximumC IncrementsC BoxC GridC EntropyC PointC NetTailC FirstGridC ChainBase ChainLimit ChainNumbers IncrementTail ChainStep ChainCover ChainSup AsymGrid UpperC TailScale MeanScale TailMean TailIntegrable Lemma62 OneSideC ModeC KernelScale ScalarC MarkovC HaarC KernelC GeometricLimit ExtractC CauchyC Lemma63 SelectC Mills64 Height64 Threshold64 Low64 Lower64 Grid64 Lemma64 Card65 Ball65 Uniform65 Lower65 Concentration65 RareC SqueezeC Proposition65 SandwichC RateC MainCE UniformCi RealNormD RealLowerD ScaleD NumeratorD RadiusD Lemma72 ParityD RealPolyD IntervalD VectorsD PairNormalD SmallBallD UpperRatioD HomD MeasD OneD SphereD Tail74 GrowthD NecessityD FlipD BaseMaxD AbelD LevyD MaximalD ReflectD InsertD CubeTailD Lower74 TightD FixedD RootD VertexD SignPackD EdgeD SwapD SlepianD RatioBoundD SeparatedD LimitD TheoremD SupportF FormF KernelF ScaleF TransferF ReductionF GridF NumeratorF DistanceF CodeF AlphabetF EntropyF PackingF GaugeF AffineF RoundF NetF PointF UpperEntropyF UpperF TheoremF; do
  lake env lean -o ".lake/build/lib/lean/$module.olean" "$module.lean"
done | tee audit.log
python3 - <<'PY'
from pathlib import Path
import re
s = Path("audit.log").read_text()
checks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", s)
expected = {"propext", "Classical.choice", "Quot.sound"}
if len(checks) != 365 or any(set(map(str.strip, t.split(","))) - expected for t in checks):
    raise SystemExit("Inspect audit.log")
PY
