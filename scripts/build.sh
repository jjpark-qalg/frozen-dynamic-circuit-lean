#!/usr/bin/env bash
# build.sh DIR chain|refute|checks|all
set -eu
cd "${1:?usage: build.sh DIR chain|refute|checks|all}"; P=QuantumComputationSpecs
case "${2:-chain}" in
  chain)  lake build $P.A5MExtra.M.G5P1Proof.Chain ;;
  refute) lake build $P.A5MExtra.M.facts_g5walka.Final $P.A5MExtra.M.facts_g5walka.TOFFProbe $P.A5MSpec.M.G3Lift.Solution ;;
  checks) lake build $P.A5MExtra.M.G5P2Spec.Check ;;
  all)    lake build $P.A5MProof.Main ;;
  *) echo "unknown target $2"; exit 2 ;;
esac
