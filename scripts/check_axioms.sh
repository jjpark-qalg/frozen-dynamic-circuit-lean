#!/usr/bin/env bash
# check_axioms.sh DIR : the axioms of the two benchmark theorems (after `build.sh DIR all`).
set -eu
cd "${1:?usage: check_axioms.sh DIR}"; T=$(mktemp --suffix=.lean); trap 'rm -f "$T"' EXIT
cat > "$T" <<'L'
import QuantumComputationSpecs.A5MProof.Main
#print axioms QuantumComputation.Specs.arcsin_correctness
#print axioms QuantumComputation.Specs.arcsin_k25_const_cost
L
OUT=$(lake env lean "$T"); echo "$OUT"
echo "$OUT" | python3 -c '
import re, sys
found = re.findall(r"depends on axioms: \[([^\]]*)\]", sys.stdin.read())
extra = {a.strip() for s in found for a in s.split(",")} - {"propext", "Classical.choice", "Quot.sound"}
print("OK" if len(found) == 2 and not extra else "FAILED %s" % sorted(extra))
sys.exit(0 if len(found) == 2 and not extra else 1)'
