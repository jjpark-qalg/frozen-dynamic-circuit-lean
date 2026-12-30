# Theorem map

Paths are relative to `lean/QuantumComputationSpecs/`. "Lean" means checked by Lean's kernel. "Tool" means also
accepted by the benchmark's judging tool against a statement file of ours; those runs were made on the
development version of the files. "Official" means accepted by the tool against the benchmark's unchanged problem file.

| Paper | Lean name | File | Evidence |
|---|---|---|---|
| Definition 1, debt judgment | `RealizesWithDebt`, `Ignores`; `Supp` | `A5MSpec/M/LP1Proof/Debt.lean`; `A5MSpec/M/LP1Spec/Sound.lean` | definition |
| Definition 2, run, residual, validity | `runG`, `validG`, `extDebt`, `outDebt`, `wrG` | `A5MSpec/M/G5P1Spec/Sim.lean` | definition |
| Translation; form check | `translateG`; `wfG` | `A5MSpec/M/G5P1Spec/GKmb.lean`, `A5MSpec/M/LP1Spec/Kmb.lean` | definition |
| Lemma 1, deferred measurement | `hmrDeferred_realizesWithDebt` | `A5MSpec/M/LP1Proof/Pieces.lean` | Lean |
| Rules G1–G4 | `realizesWithDebt_seq`, `_frame`, `_congr_out`, `_congr_in` | `A5MSpec/M/LP1Proof/Debt.lean` | Lean, tool |
| Rule G5 | `realizesCleanSubroutine_of_cleanOn` | `A5MSpec/M/LP1Proof/Debt.lean` | Lean, tool |
| Rule G5'' | `realizesCleanSubroutine_of_cleanOn_frame` | `A5MSpec/M/G3Lift/Solution.lean`, `LiftG5.lean` | Lean, tool |
| **Theorem 1, chain rule** | `chain_meas`; `chain_meas_core` | `A5MExtra/M/G5P1Proof/Chain.lean`; `A5MSpec/M/G5P1Proof/Core.lean` | Lean, tool |
| **Theorem 2(a), closure** | `body_closed` | `A5MSpec/M/G5P2Proof/Close.lean` | Lean, tool |
| **Theorem 2(b), all inputs are valid** | `full_run` (first part); `body_valid_frame`, `hpipe_sound`, `all_cases` | `A5MProof/M/A2BTProof/Full.lean`; `HybAll.lean`, `HybInit.lean`, `HybCasesAll.lean` | Lean, tool |
| Gate count | `body_count_T`, `body_count_TOFF` | `A5MSpec/M/G5P2Proof/Cost.lean` | Lean, tool |
| **Theorem 3**, table addition | `full_run` (second part) | `A5MProof/M/A2BTProof/Full.lean` | Lean, tool |
| **Theorem 3**, table equals the integer model | `zC_eq_z40Fin_on_valid`; `zRegFin_eq_z40Fin`, `zReg_eq_z40` | `A5MProof/M/A2BTProof/Full.lean`; `A5MSpec/M/G4BrProof/Bridge.lean` | Lean, tool |
| **Theorem 3**, accuracy of the model | `accurate_all` | `A5MProof/M/LP2CGEN2/SolutionAll.lean` | Lean, tool |
| **Theorem 4, transport** | `program_realizes`; `program_count_T`, `program_count_TOFF`, `program_spacetime` | `A5MProof/M/A4Proof/Corr.lean`; `A5MSpec/M/A4Proof/Cost.lean` | Lean, tool |
| Steps of transport | `translateG_ren`; `chain_VF`; `realizesCleanSubroutine_tree`, `count_tree` | `A5MSpec/M/A4Proof/RenSyn.lean`; `A5MSpec/M/A4Proof/Ren.lean`; `A5MSpec/M/G2CPS/Transfer.lean` | Lean |
| **Theorem 5, benchmark theorems** | `arcsin_correctness`, `arcsin_k25_const_cost` | `A5MProof/Main.lean` | Lean, official |
| Theorem 5, other precisions | `arcsin_correctness_general` | `A5MProof/M/A5Q/Solution.lean` | Lean, tool |
| List of Figure 1 | `lA_valid` | `A5MExtra/M/G5P1Proof/Chain.lean` | Lean |
| List of refutation 1 under the chain rule | `cex_premises`, `cex_debt_meas_time`, `cex_old_reading_invalid` | `A5MExtra/M/G5P1Proof/Chain.lean` | Lean |
| Refutations 1–3 (Table 4) | `not_chain_gen`, `not_walk_load`; `block_count_TOFF_false` | `A5MExtra/M/facts_g5walka/Final.lean`; `TOFFProbe.lean` | Lean |
| Refutation 4 (Table 4) | `naiveG5'_false` | `A5MSpec/M/G3Lift/Solution.lean`, `LiftNaive.lean` | Lean, tool |
| The Lean list is the circuit file; counts | `body`; `#guard` checks | `A5MSpec/M/G5P2Spec/Body.lean`; `A5MExtra/M/G5P2Spec/Check.lean`, `EmitKmx.lean` | hashing and testing |
| Boundary audit (Table 5) | — | not in this repository | measured |
| Reduction to a reversible circuit (Appendix B.2) | — | — | paper proof |

## Folder names

The names are those of the development. A folder ending in `Spec` holds definitions, one ending in `Proof` holds proofs.

| Folder | Content |
|---|---|
| `LP1Spec`, `LP1Proof` | The debt judgment, its composition rules, the judgment for single instructions, the block `b_add_C0` |
| `G5P1Spec`, `G5P1Proof` | Translation, classical run, chain rule, circuit data of the later blocks |
| `G5P2Spec`, `G5P2Proof` | The whole instruction list `body`, its closure and gate count |
| `A2BTSpec`, `A2BTProof` | The checker for all inputs, and the table that the circuit adds |
| `LP1E*`, `LP1F*` | The barrel shift and the two Horner blocks |
| `G4BrSpec`, `G4BrProof` | Register-level model of the table equals the integer model |
| `LP2Spec`, `LP2Proof`, `LP2C`, `LP2D1`, `LP2CGEN`, `LP2CGEN2`, `G7Near1`, `G7Band` | Accuracy of the integer model, cell by cell |
| `G2CPS`, `G3Lift`, `A4Spec`, `A4Proof` | One classical variable, all placements of the registers |
| `G1Disp`, `A5K`, `A5Q` | The generic circuit for other precisions, and the two branches put together |
| `A5MSpec/M`, `A5MProof/M` | The above as Lean `module` files; the split into two folders has no meaning for the reader |
| `A5MExtra/M` | Files outside the benchmark solution: worked examples, checks, refutations |

Some comments mention files of the development that are not included, for example statement files with the same name as
a proof file.
