#!/usr/bin/env bash
# judge.sh DIR OUT : the benchmark's judging tool on our solution, with the unchanged problem file and configuration.
# The problem file and the configuration name the same module, so there are two steps: export the untouched problem
# file, then put our solution in its place and compare.  The problem file is put back at the end.
set -u
D=$(cd "${1:?usage: judge.sh DIR OUT}" && pwd); mkdir -p "${2:?usage: judge.sh DIR OUT}"; OUT=$(cd "$2" && pwd); cd "$D"
P=QuantumComputationSpecs/Primitives/Arcsin.lean; M=QuantumComputationSpecs.Primitives.Arcsin; Q=QuantumComputation.Specs
C=QuantumComputationSpecs/ChallengeJsons/Primitives/ArcsinK25ConstCost.json
[ "$(git rev-parse HEAD)" = 489edc7039aa4cdded53724b39ea90e33d2c88b4 ] || { echo "not at the fixed commit"; exit 1; }
[ -z "$(git diff --stat HEAD)" ] || { echo "files of the benchmark differ from the commit"; exit 1; }
trap 'git checkout -q -- "$P"' EXIT
DECLS=(Quot Quot.mk Quot.lift Quot.ind $Q.arcsin_correctness $Q.arcsin_k25_const_cost propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
  $Q.arcsinAncillas $Q.arcsinProgram $Q.arcsinK25ConstCost)
lake build $M > "$OUT/problem_build.log" 2>&1 || { echo "the problem file does not build"; exit 1; }
lake env leanexport $M -- "${DECLS[@]}" > "$OUT/problem.ndjson" 2> "$OUT/export.log" || { echo "export failed"; exit 1; }
cp QuantumComputationSpecs/A5MProof/Main.lean "$P" || exit 1
lake build $M > "$OUT/solution_build.log" 2>&1 || { echo "the solution does not build"; exit 1; }
lake comparator --config "$C" --challenge-from-export "$OUT/problem.ndjson" > "$OUT/comparator.log" 2>&1; rc=$?
echo "comparator return code $rc"; tail -2 "$OUT/comparator.log"; exit $rc
