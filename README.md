# Certifying a Frozen Dynamic Quantum Circuit with Deferred Corrections in Lean

Lean 4 development and circuit file for the paper of the same title by **Jung Jun Park**
(Independent Researcher, Seoul). arXiv: *to be added*.

Measurement-based uncomputation erases an ancilla by a mid-circuit measurement, which may leave a sign on the
state. This repository proves, in Lean, that a fixed circuit whose sign corrections come only after many later
gates is correct, without editing the circuit.

## Results

| Result | Where |
|---|---|
| **Chain rule.** For any well-formed instruction list over the circuit's gate set, a quantum correctness statement follows from a condition on a classical run (the condition excludes unconditional phase gates) | [`Core.lean`](lean/QuantumComputationSpecs/A5MSpec/M/G5P1Proof/Core.lean), [`Chain.lean`](lean/QuantumComputationSpecs/A5MExtra/M/G5P1Proof/Chain.lean) |
| **One frozen circuit.** 108 qubits, 38,376 instructions, 133 deferred corrections: every deferred correction is accounted for on all inputs with clean ancillas | [`Close.lean`](lean/QuantumComputationSpecs/A5MSpec/M/G5P2Proof/Close.lean), [`Full.lean`](lean/QuantumComputationSpecs/A5MProof/M/A2BTProof/Full.lean) |
| **Benchmark theorems.** Correctness and cost (4,552 T gates, no Toffoli gate, T count × qubits ≤ 491,616) of the fixed-point arcsine problem of [formal-quantum-computation](https://github.com/google-deepmind/formal-quantum-computation) | [`Main.lean`](lean/QuantumComputationSpecs/A5MProof/Main.lean) |
| **Counterexamples.** Three block-level statements and one transport rule that look right and are false | [`facts_g5walka/`](lean/QuantumComputationSpecs/A5MExtra/M/facts_g5walka), [`LiftNaive.lean`](lean/QuantumComputationSpecs/A5MSpec/M/G3Lift/LiftNaive.lean) |

The proved theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide`; the three
false statements are recorded with `sorry` and refuted.
The benchmark's own judging tool accepted both benchmark theorems against the unchanged problem file. The author made
that run on the development version, whose code is the same. See [docs/RESULTS.md](docs/RESULTS.md) for the record and [docs/LIMITS.md](docs/LIMITS.md) for
what is *not* proved. The circuit is not the cheapest known one for this problem, and cost is not the point here.

## Contents

| Folder | Content |
|---|---|
| `lean/` | The Lean files, to be placed in a checkout of the benchmark repository |
| `circuit/` | The frozen circuit file, its text form, SHA-256 digests |
| `scripts/` | Setup, build, judging, and the check that the Lean data is the circuit file |
| `docs/` | [Theorem map](docs/THEOREMS.md), [how to reproduce](docs/REPRODUCE.md), [results](docs/RESULTS.md), [limits](docs/LIMITS.md) |

## Quick start

```bash
bash scripts/setup.sh ../fqc          # benchmark repository at the fixed commit, plus our Lean files
bash scripts/build.sh ../fqc chain    # the chain rule and the worked examples only
bash scripts/build.sh ../fqc all      # everything; several hours, up to 10 GiB of memory per step
```

The paper also reports measurements of the circuit (the boundary audit). The Python scripts behind them are not part of
this repository.

## Use of AI tools

AI tools were used in this work. All formal results are checked by Lean's kernel, and the author takes full
responsibility for the content.

## License

Apache License 2.0. Some files contain material from the benchmark repository, Copyright 2026 Google LLC; see
[NOTICE](NOTICE).
