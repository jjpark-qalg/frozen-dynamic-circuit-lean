# Certifying a Frozen Dynamic Quantum Circuit with Deferred Corrections in Lean

Lean 4 development and circuit file for the paper of the same title, [arXiv:2612.49592](https://arxiv.org/abs/2612.49592).

Measurement-based uncomputation erases an ancilla by a mid-circuit measurement, which may leave a sign on the
state. This repository proves, in Lean, that a fixed circuit whose sign corrections come only after many later
gates is correct, without editing the circuit.

## Results

| Result | Where |
|---|---|
| **Chain rule.** For any well-formed instruction list over the circuit's Hadamard-free gate set, a quantum correctness statement follows from a condition on a classical run (the condition also excludes unconditional phase gates) | [`Core.lean`](lean/QuantumComputationSpecs/A5MSpec/M/G5P1Proof/Core.lean), [`Chain.lean`](lean/QuantumComputationSpecs/A5MExtra/M/G5P1Proof/Chain.lean) |
| **One frozen circuit.** 108 qubits, 38,376 instructions, 133 measurements with deferred corrections: every sign that they leave is corrected, on all inputs with clean ancillas | [`Close.lean`](lean/QuantumComputationSpecs/A5MSpec/M/G5P2Proof/Close.lean), [`Full.lean`](lean/QuantumComputationSpecs/A5MProof/M/A2BTProof/Full.lean) |
| **Benchmark theorems.** The fixed-point arcsine problem of [formal-quantum-computation](https://github.com/google-deepmind/formal-quantum-computation): correctness at every precision that the problem allows, and cost at 25-bit precision (4,552 T gates, no Toffoli gate, T count × qubits ≤ 491,616). The frozen circuit is used in the 25-bit case with error bound 1.25 × 10⁻⁷; a generic table circuit covers the other cases | [`Main.lean`](lean/QuantumComputationSpecs/A5MProof/Main.lean) |
| **Counterexamples.** Three block-level statements and one transport rule that look right and are false | [`facts_g5walka/`](lean/QuantumComputationSpecs/A5MExtra/M/facts_g5walka), [`LiftNaive.lean`](lean/QuantumComputationSpecs/A5MSpec/M/G3Lift/LiftNaive.lean) |

The proved theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide`.
All four false statements are refuted. The three block-level ones, which lie outside the benchmark solution, are recorded
with `sorry` in place of a proof.
The benchmark's own judging tool accepted both benchmark theorems against the unchanged problem file. See [docs/RESULTS.md](docs/RESULTS.md) for the record and [docs/LIMITS.md](docs/LIMITS.md) for
what is *not* proved. The circuit is not the cheapest known one for this problem, and cost is not the point here.

## Contents

| Folder | Content |
|---|---|
| `lean/` | The Lean files, to be placed in a checkout of the benchmark repository |
| `circuit/` | The frozen circuit file, its text form, SHA-256 digests |
| `scripts/` | Setup, build, judging, and the check that the Lean data is the circuit file |
| `docs/` | [Theorem map](docs/THEOREMS.md), [how to reproduce](docs/REPRODUCE.md), [results](docs/RESULTS.md), [limits](docs/LIMITS.md) |

## Quick start

You need Linux, `git`, Python 3 and [`elan`](https://leanprover-community.github.io/get_started.html), which installs Lean
4.35.0 by itself.

```bash
bash scripts/setup.sh ../fqc          # benchmark repository at the fixed commit, plus our Lean files
bash scripts/build.sh ../fqc chain    # the chain rule and the worked examples only
bash scripts/build.sh ../fqc all      # the benchmark solution, 544 modules; several hours
```

The heaviest modules need about 6 GiB of memory each, and modules are built in parallel. Unless there is memory for many
of them at once, set `LEAN_NUM_THREADS` to a small number before the last command.

[docs/REPRODUCE.md](docs/REPRODUCE.md) describes the other checks: the refutations and static checks (`build.sh`), the
benchmark's judging tool (`judge.sh`), the axioms (`check_axioms.sh`), and the comparison of the Lean data with the
circuit file (`check_circuit_data.sh`).

The paper also reports measurements of the circuit (the boundary audit). The Python scripts behind them are not part of
this repository.

## Use of AI tools

AI coding agents based on large language models were used to generate the circuit and to write the Lean proofs. All formal
results are checked by Lean's kernel, and the author takes full responsibility for the content.

## License

Apache License 2.0. Some files contain material from the benchmark repository, Copyright 2026 Google LLC; see
[NOTICE](NOTICE).
