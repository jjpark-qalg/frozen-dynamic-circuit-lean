# Results of the author's runs

One desktop computer, 16 threads, at most 10 GiB of memory per step. All times are single measurements.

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

These runs were made on the development version of the files. The 544 modules of the solution (`A5MSpec`, `A5MProof`)
differ from it only in comments: removing the comments from both gives the same text.

The files of `A5MExtra` are outside the solution. Compared with the development version, their imports were changed, and
two unproved statements that no refutation uses, with their definitions, were left out.

| Check of the files of this repository | Result (2026-12-28) |
|---|---|
| `A5MExtra`: chain rule, static checks, refutations 1–3 | built; axioms `propext`, `Classical.choice`, `Quot.sound` |
| Refutation 4, `body_closed`, gate count | built |
| Lean circuit data against `circuit.kmx` | `ALL_EQUAL` |
| Build of all 544 modules, judgment, axioms | **to be filled in before release** |
