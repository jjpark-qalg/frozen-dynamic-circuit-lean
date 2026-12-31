# How to reproduce

You need Linux, `git`, Python 3 and [`elan`](https://leanprover-community.github.io/get_started.html). The first setup
downloads Mathlib's build cache. The scripts use GNU tools such as `sha256sum` and were run on Ubuntu 24.04 only.

## 1. Setup

```bash
bash scripts/setup.sh DIR
```

clones [formal-quantum-computation](https://github.com/google-deepmind/formal-quantum-computation) into `DIR` at commit
`489edc7`, checks the SHA-256 of the problem file and of its configuration, and copies `lean/QuantumComputationSpecs/*`
into it. No file of the benchmark is changed.

## 2. Build

```bash
bash scripts/build.sh DIR chain      # chain rule and worked examples
bash scripts/build.sh DIR refute     # the four refutations
bash scripts/build.sh DIR checks     # static checks of the circuit data
bash scripts/build.sh DIR all        # the benchmark solution, 544 modules
```

`all` takes several hours. The heaviest steps are the 16 files `A2BTProof/HybCases*.lean`, about 215 s and 6 GiB each.
Modules are built in parallel, so set `LEAN_NUM_THREADS` to a small number unless there is memory for many of them at
once. The author built at most five modules at a time, and these 16 files two at a time, on a machine with 17 GiB of
memory.

## 3. Judge

```bash
bash scripts/judge.sh DIR OUT
```

builds and exports the unchanged problem file, puts `A5MProof/Main.lean` in its place, runs `lake comparator` with the
benchmark's configuration, and puts the problem file back. It took about 3.5 hours for the author. The expected last line
is `Your solution is okay!`, with return code 0.

## 4. Axioms

```bash
bash scripts/check_axioms.sh DIR
```

fails if either benchmark theorem uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

## 5. The Lean data is the circuit file

```bash
bash scripts/check_circuit_data.sh DIR
```

prints the Lean list as text and compares it, segment by segment, with `circuit/circuit.kmx`. The expected last line is
`ALL_EQUAL`.
