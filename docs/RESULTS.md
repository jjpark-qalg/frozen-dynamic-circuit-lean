# Results of the author's runs

One desktop computer, 16 threads. All times are single measurements.

## The files of this repository

Run on 2026-12-30 and 31 from an empty directory, with the scripts in `scripts/`. To limit memory, the modules were built
in groups with `lake build` before `build.sh all`.

| Check | Result |
|---|---|
| `setup.sh` | ok, 94 s |
| Build of all 544 modules of the solution | ok, 6,297 s in total, up to five modules at a time |
| Chain rule and worked examples, refutations 1–4, static checks | built |
| Axioms of both benchmark theorems | `propext`, `Classical.choice`, `Quot.sound` |
| Lean circuit data against `circuit.kmx` | `ALL_EQUAL` |
| Judgment of the two benchmark theorems (`judge.sh`) | return code 0, "Your solution is okay!", 13,676 s |
| `leanchecker` on the 544 modules | all return code 0 |

## The development version

The paper reports the numbers of these earlier runs, with at most 10 GiB of memory per step.

| Item | Value |
|---|---|
| Lean | 4.35.0 |
| Benchmark repository | `489edc7039aa4cdded53724b39ea90e33d2c88b4` |
| Problem file `Primitives/Arcsin.lean`, SHA-256 | `40d0ce83f1a0231554aa9930f4b65836bf478d8c3d2d8218ce2180cd66ef48ff` |
| Configuration `ArcsinK25ConstCost.json`, SHA-256 | `1d47ecdf0176cafe37b49b9feffd21201261446b94860a52701f777121502241` |
| Judgment of the two benchmark theorems | return code 0, "Your solution is okay!", 12,743 s (2026-12-25); repeated the same day, 12,834 s |
| Axioms of both theorems | `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` on the 544 modules | all return code 0, 13,717 s in total, at most 7.6 GiB |
| Build of `A5MProof` | 10,761 s in total, at most 6.3 GiB |

The 544 modules of the solution (`A5MSpec`, `A5MProof`) in this repository differ from the development version only in
comments: removing the comments from both gives the same text.

The files of `A5MExtra` are outside the solution. Compared with the development version, their imports were changed, and
two unproved statements that no refutation uses, with their definitions, were left out.
