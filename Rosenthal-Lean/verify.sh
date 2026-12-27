#!/usr/bin/env bash
set -eu
for name in RosScale RosCount RosBlocks RosComplex RosReverse RosBinom RosMarked RosUnion RosExist RosSparse RosBridge RosLog RosParam RosUniform RosTail RosChoice RosDyadic RosMinkowski RosGeo RosFamily RosSort RosDense RosPartition RosAssembly RosCost RosRound RosPadding RosEuclid RosSum RosMiddle RosNorm RosUpper RosMain RosSigns RosRows RosKh RosJSCalc RosJS RosGaussian RosFinal RosBudget RosJensen RosMGF RosLow RosRandom RosMatrix RosNet RosExtend RosComplete RosCheck; do
  echo "$name"
  bash check.sh "$name"
done
echo EXIT=0
