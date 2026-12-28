#!/usr/bin/env bash
# setup.sh DIR : the benchmark repository at the fixed commit, plus the Lean files of this repository.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd); D=${1:?usage: setup.sh DIR}
C=489edc7039aa4cdded53724b39ea90e33d2c88b4
[ ! -e "$D" ] || { echo "$D exists; give a new directory"; exit 1; }
git clone https://github.com/google-deepmind/formal-quantum-computation "$D"
cd "$D"; git checkout -q --detach $C
sha256sum -c - <<'S'
40d0ce83f1a0231554aa9930f4b65836bf478d8c3d2d8218ce2180cd66ef48ff  QuantumComputationSpecs/Primitives/Arcsin.lean
1d47ecdf0176cafe37b49b9feffd21201261446b94860a52701f777121502241  QuantumComputationSpecs/ChallengeJsons/Primitives/ArcsinK25ConstCost.json
S
cp -r "$HERE"/lean/QuantumComputationSpecs/* QuantumComputationSpecs/
[ -z "$(git diff --stat HEAD)" ] || { echo "files of the benchmark differ from the commit"; exit 1; }
lake exe cache get
echo "ready: $D"
