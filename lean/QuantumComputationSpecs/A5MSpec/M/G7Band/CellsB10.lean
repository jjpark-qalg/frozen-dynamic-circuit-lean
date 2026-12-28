/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B10 kernel checks: cids
[35, 34, 33, 32, 31, 30, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10,
9, 8, 7, 6, 5, 4, 3, 2, 1, 0]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per
declaration. Model points evaluated by the kernel: 960 (`z40 A` once per magnitude, positive side
only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c35_0 : checkTree posCheckS 6 8387585 = true := by decide +kernel
theorem c35_1 : checkTree posCheckS 6 8387649 = true := by decide +kernel

theorem c35_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8387585 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c35_0
  · exact c35_1

theorem cell35 : AccurateOn 8387585 8387712 :=
  cell_of_blocks 8387585 6 2 _ _ (by norm_num) (by norm_num) c35_blk

theorem c34_0 : checkTree posCheckS 6 8387713 = true := by decide +kernel

theorem c34_blk : ∀ i, i < 1 → checkTree posCheckS 6 (8387713 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c34_0

theorem cell34 : AccurateOn 8387713 8387776 :=
  cell_of_blocks 8387713 6 1 _ _ (by norm_num) (by norm_num) c34_blk

theorem c33_0 : checkTree posCheckS 6 8387777 = true := by decide +kernel

theorem c33_blk : ∀ i, i < 1 → checkTree posCheckS 6 (8387777 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c33_0

theorem cell33 : AccurateOn 8387777 8387840 :=
  cell_of_blocks 8387777 6 1 _ _ (by norm_num) (by norm_num) c33_blk

theorem c32_0 : checkTree posCheckS 6 8387841 = true := by decide +kernel

theorem c32_blk : ∀ i, i < 1 → checkTree posCheckS 6 (8387841 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c32_0

theorem cell32 : AccurateOn 8387841 8387904 :=
  cell_of_blocks 8387841 6 1 _ _ (by norm_num) (by norm_num) c32_blk

theorem c31_0 : checkTree posCheckS 6 8387905 = true := by decide +kernel

theorem c31_blk : ∀ i, i < 1 → checkTree posCheckS 6 (8387905 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c31_0

theorem cell31 : AccurateOn 8387905 8387968 :=
  cell_of_blocks 8387905 6 1 _ _ (by norm_num) (by norm_num) c31_blk

theorem c30_0 : checkTree posCheckS 6 8387969 = true := by decide +kernel

theorem c30_blk : ∀ i, i < 1 → checkTree posCheckS 6 (8387969 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c30_0

theorem cell30 : AccurateOn 8387969 8388032 :=
  cell_of_blocks 8387969 6 1 _ _ (by norm_num) (by norm_num) c30_blk

theorem c29_0 : checkTree posCheckS 6 8388033 = true := by decide +kernel

theorem c29_blk : ∀ i, i < 1 → checkTree posCheckS 6 (8388033 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c29_0

theorem cell29 : AccurateOn 8388033 8388096 :=
  cell_of_blocks 8388033 6 1 _ _ (by norm_num) (by norm_num) c29_blk

theorem c27_0 : checkTree posCheckS 5 8388161 = true := by decide +kernel

theorem c27_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388161 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c27_0

theorem cell27 : AccurateOn 8388161 8388192 :=
  cell_of_blocks 8388161 5 1 _ _ (by norm_num) (by norm_num) c27_blk

theorem c26_0 : checkTree posCheckS 5 8388193 = true := by decide +kernel

theorem c26_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388193 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c26_0

theorem cell26 : AccurateOn 8388193 8388224 :=
  cell_of_blocks 8388193 5 1 _ _ (by norm_num) (by norm_num) c26_blk

theorem c25_0 : checkTree posCheckS 5 8388225 = true := by decide +kernel

theorem c25_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388225 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c25_0

theorem cell25 : AccurateOn 8388225 8388256 :=
  cell_of_blocks 8388225 5 1 _ _ (by norm_num) (by norm_num) c25_blk

theorem c24_0 : checkTree posCheckS 5 8388257 = true := by decide +kernel

theorem c24_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388257 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c24_0

theorem cell24 : AccurateOn 8388257 8388288 :=
  cell_of_blocks 8388257 5 1 _ _ (by norm_num) (by norm_num) c24_blk

theorem c23_0 : checkTree posCheckS 5 8388289 = true := by decide +kernel

theorem c23_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388289 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c23_0

theorem cell23 : AccurateOn 8388289 8388320 :=
  cell_of_blocks 8388289 5 1 _ _ (by norm_num) (by norm_num) c23_blk

theorem c22_0 : checkTree posCheckS 5 8388321 = true := by decide +kernel

theorem c22_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388321 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c22_0

theorem cell22 : AccurateOn 8388321 8388352 :=
  cell_of_blocks 8388321 5 1 _ _ (by norm_num) (by norm_num) c22_blk

theorem c21_0 : checkTree posCheckS 5 8388353 = true := by decide +kernel

theorem c21_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388353 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c21_0

theorem cell21 : AccurateOn 8388353 8388384 :=
  cell_of_blocks 8388353 5 1 _ _ (by norm_num) (by norm_num) c21_blk

theorem c20_0 : checkTree posCheckS 5 8388385 = true := by decide +kernel

theorem c20_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388385 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c20_0

theorem cell20 : AccurateOn 8388385 8388416 :=
  cell_of_blocks 8388385 5 1 _ _ (by norm_num) (by norm_num) c20_blk

theorem c19_0 : checkTree posCheckS 5 8388417 = true := by decide +kernel

theorem c19_blk : ∀ i, i < 1 → checkTree posCheckS 5 (8388417 + 2 ^ 5 * i) = true := by
  intro i hi
  interval_cases i
  · exact c19_0

theorem cell19 : AccurateOn 8388417 8388448 :=
  cell_of_blocks 8388417 5 1 _ _ (by norm_num) (by norm_num) c19_blk

theorem c18_0 : checkTree posCheckS 4 8388449 = true := by decide +kernel

theorem c18_blk : ∀ i, i < 1 → checkTree posCheckS 4 (8388449 + 2 ^ 4 * i) = true := by
  intro i hi
  interval_cases i
  · exact c18_0

theorem cell18 : AccurateOn 8388449 8388464 :=
  cell_of_blocks 8388449 4 1 _ _ (by norm_num) (by norm_num) c18_blk

theorem c17_0 : checkTree posCheckS 4 8388465 = true := by decide +kernel

theorem c17_blk : ∀ i, i < 1 → checkTree posCheckS 4 (8388465 + 2 ^ 4 * i) = true := by
  intro i hi
  interval_cases i
  · exact c17_0

theorem cell17 : AccurateOn 8388465 8388480 :=
  cell_of_blocks 8388465 4 1 _ _ (by norm_num) (by norm_num) c17_blk

theorem c16_0 : checkTree posCheckS 4 8388481 = true := by decide +kernel

theorem c16_blk : ∀ i, i < 1 → checkTree posCheckS 4 (8388481 + 2 ^ 4 * i) = true := by
  intro i hi
  interval_cases i
  · exact c16_0

theorem cell16 : AccurateOn 8388481 8388496 :=
  cell_of_blocks 8388481 4 1 _ _ (by norm_num) (by norm_num) c16_blk

theorem c15_0 : checkTree posCheckS 4 8388497 = true := by decide +kernel

theorem c15_blk : ∀ i, i < 1 → checkTree posCheckS 4 (8388497 + 2 ^ 4 * i) = true := by
  intro i hi
  interval_cases i
  · exact c15_0

theorem cell15 : AccurateOn 8388497 8388512 :=
  cell_of_blocks 8388497 4 1 _ _ (by norm_num) (by norm_num) c15_blk

theorem c14_0 : checkTree posCheckS 4 8388513 = true := by decide +kernel

theorem c14_blk : ∀ i, i < 1 → checkTree posCheckS 4 (8388513 + 2 ^ 4 * i) = true := by
  intro i hi
  interval_cases i
  · exact c14_0

theorem cell14 : AccurateOn 8388513 8388528 :=
  cell_of_blocks 8388513 4 1 _ _ (by norm_num) (by norm_num) c14_blk

theorem c13_0 : checkTree posCheckS 4 8388529 = true := by decide +kernel

theorem c13_blk : ∀ i, i < 1 → checkTree posCheckS 4 (8388529 + 2 ^ 4 * i) = true := by
  intro i hi
  interval_cases i
  · exact c13_0

theorem cell13 : AccurateOn 8388529 8388544 :=
  cell_of_blocks 8388529 4 1 _ _ (by norm_num) (by norm_num) c13_blk

theorem c12_0 : checkTree posCheckS 3 8388545 = true := by decide +kernel

theorem c12_blk : ∀ i, i < 1 → checkTree posCheckS 3 (8388545 + 2 ^ 3 * i) = true := by
  intro i hi
  interval_cases i
  · exact c12_0

theorem cell12 : AccurateOn 8388545 8388552 :=
  cell_of_blocks 8388545 3 1 _ _ (by norm_num) (by norm_num) c12_blk

theorem c11_0 : checkTree posCheckS 3 8388553 = true := by decide +kernel

theorem c11_blk : ∀ i, i < 1 → checkTree posCheckS 3 (8388553 + 2 ^ 3 * i) = true := by
  intro i hi
  interval_cases i
  · exact c11_0

theorem cell11 : AccurateOn 8388553 8388560 :=
  cell_of_blocks 8388553 3 1 _ _ (by norm_num) (by norm_num) c11_blk

theorem c10_0 : checkTree posCheckS 3 8388561 = true := by decide +kernel

theorem c10_blk : ∀ i, i < 1 → checkTree posCheckS 3 (8388561 + 2 ^ 3 * i) = true := by
  intro i hi
  interval_cases i
  · exact c10_0

theorem cell10 : AccurateOn 8388561 8388568 :=
  cell_of_blocks 8388561 3 1 _ _ (by norm_num) (by norm_num) c10_blk

theorem c9_0 : checkTree posCheckS 3 8388569 = true := by decide +kernel

theorem c9_blk : ∀ i, i < 1 → checkTree posCheckS 3 (8388569 + 2 ^ 3 * i) = true := by
  intro i hi
  interval_cases i
  · exact c9_0

theorem cell9 : AccurateOn 8388569 8388576 :=
  cell_of_blocks 8388569 3 1 _ _ (by norm_num) (by norm_num) c9_blk

theorem c8_0 : checkTree posCheckS 3 8388577 = true := by decide +kernel

theorem c8_blk : ∀ i, i < 1 → checkTree posCheckS 3 (8388577 + 2 ^ 3 * i) = true := by
  intro i hi
  interval_cases i
  · exact c8_0

theorem cell8 : AccurateOn 8388577 8388584 :=
  cell_of_blocks 8388577 3 1 _ _ (by norm_num) (by norm_num) c8_blk

theorem c7_0 : checkTree posCheckS 2 8388585 = true := by decide +kernel

theorem c7_blk : ∀ i, i < 1 → checkTree posCheckS 2 (8388585 + 2 ^ 2 * i) = true := by
  intro i hi
  interval_cases i
  · exact c7_0

theorem cell7 : AccurateOn 8388585 8388588 :=
  cell_of_blocks 8388585 2 1 _ _ (by norm_num) (by norm_num) c7_blk

theorem c6_0 : checkTree posCheckS 2 8388589 = true := by decide +kernel

theorem c6_blk : ∀ i, i < 1 → checkTree posCheckS 2 (8388589 + 2 ^ 2 * i) = true := by
  intro i hi
  interval_cases i
  · exact c6_0

theorem cell6 : AccurateOn 8388589 8388592 :=
  cell_of_blocks 8388589 2 1 _ _ (by norm_num) (by norm_num) c6_blk

theorem c5_0 : checkTree posCheckS 2 8388593 = true := by decide +kernel

theorem c5_blk : ∀ i, i < 1 → checkTree posCheckS 2 (8388593 + 2 ^ 2 * i) = true := by
  intro i hi
  interval_cases i
  · exact c5_0

theorem cell5 : AccurateOn 8388593 8388596 :=
  cell_of_blocks 8388593 2 1 _ _ (by norm_num) (by norm_num) c5_blk

theorem c4_0 : checkTree posCheckS 2 8388597 = true := by decide +kernel

theorem c4_blk : ∀ i, i < 1 → checkTree posCheckS 2 (8388597 + 2 ^ 2 * i) = true := by
  intro i hi
  interval_cases i
  · exact c4_0

theorem cell4 : AccurateOn 8388597 8388600 :=
  cell_of_blocks 8388597 2 1 _ _ (by norm_num) (by norm_num) c4_blk

theorem c3_0 : checkTree posCheckS 1 8388601 = true := by decide +kernel

theorem c3_blk : ∀ i, i < 1 → checkTree posCheckS 1 (8388601 + 2 ^ 1 * i) = true := by
  intro i hi
  interval_cases i
  · exact c3_0

theorem cell3 : AccurateOn 8388601 8388602 :=
  cell_of_blocks 8388601 1 1 _ _ (by norm_num) (by norm_num) c3_blk

theorem c2_0 : checkTree posCheckS 1 8388603 = true := by decide +kernel

theorem c2_blk : ∀ i, i < 1 → checkTree posCheckS 1 (8388603 + 2 ^ 1 * i) = true := by
  intro i hi
  interval_cases i
  · exact c2_0

theorem cell2 : AccurateOn 8388603 8388604 :=
  cell_of_blocks 8388603 1 1 _ _ (by norm_num) (by norm_num) c2_blk

theorem c1_0 : checkTree posCheckS 1 8388605 = true := by decide +kernel

theorem c1_blk : ∀ i, i < 1 → checkTree posCheckS 1 (8388605 + 2 ^ 1 * i) = true := by
  intro i hi
  interval_cases i
  · exact c1_0

theorem cell1 : AccurateOn 8388605 8388606 :=
  cell_of_blocks 8388605 1 1 _ _ (by norm_num) (by norm_num) c1_blk

theorem c0_0 : checkTree posCheckS 1 8388607 = true := by decide +kernel

theorem c0_blk : ∀ i, i < 1 → checkTree posCheckS 1 (8388607 + 2 ^ 1 * i) = true := by
  intro i hi
  interval_cases i
  · exact c0_0

theorem cell0 : AccurateOn 8388607 8388608 :=
  cell_of_blocks 8388607 1 1 _ _ (by norm_num) (by norm_num) c0_blk

end LP2Spec.M40.G7B
