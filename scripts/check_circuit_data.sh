#!/usr/bin/env bash
# check_circuit_data.sh DIR : prints the Lean circuit data as text and compares it with circuit/circuit.kmx.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd); cd "${1:?usage: check_circuit_data.sh DIR}"
(cd "$HERE/circuit" && sha256sum -c SHA256SUMS)
T=$(mktemp); trap 'rm -f "$T"' EXIT
lake build QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
lake env lean QuantumComputationSpecs/A5MExtra/M/G5P2Spec/EmitKmx.lean > "$T"
python3 "$HERE/scripts/compare_circuit_data.py" "$HERE/circuit" "$T"
