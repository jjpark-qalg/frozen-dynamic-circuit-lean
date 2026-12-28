/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B04 kernel checks: cids
[73, 72, 71, 70]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per declaration.
Model points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c73_0 : checkTree posCheckS 6 8375297 = true := by decide +kernel
theorem c73_1 : checkTree posCheckS 6 8375361 = true := by decide +kernel
theorem c73_2 : checkTree posCheckS 6 8375425 = true := by decide +kernel
theorem c73_3 : checkTree posCheckS 6 8375489 = true := by decide +kernel
theorem c73_4 : checkTree posCheckS 6 8375553 = true := by decide +kernel
theorem c73_5 : checkTree posCheckS 6 8375617 = true := by decide +kernel
theorem c73_6 : checkTree posCheckS 6 8375681 = true := by decide +kernel
theorem c73_7 : checkTree posCheckS 6 8375745 = true := by decide +kernel

theorem c73_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8375297 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c73_0
  · exact c73_1
  · exact c73_2
  · exact c73_3
  · exact c73_4
  · exact c73_5
  · exact c73_6
  · exact c73_7

theorem cell73 : AccurateOn 8375297 8375808 :=
  cell_of_blocks 8375297 6 8 _ _ (by norm_num) (by norm_num) c73_blk

theorem c72_0 : checkTree posCheckS 6 8375809 = true := by decide +kernel
theorem c72_1 : checkTree posCheckS 6 8375873 = true := by decide +kernel
theorem c72_2 : checkTree posCheckS 6 8375937 = true := by decide +kernel
theorem c72_3 : checkTree posCheckS 6 8376001 = true := by decide +kernel
theorem c72_4 : checkTree posCheckS 6 8376065 = true := by decide +kernel
theorem c72_5 : checkTree posCheckS 6 8376129 = true := by decide +kernel
theorem c72_6 : checkTree posCheckS 6 8376193 = true := by decide +kernel
theorem c72_7 : checkTree posCheckS 6 8376257 = true := by decide +kernel

theorem c72_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8375809 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c72_0
  · exact c72_1
  · exact c72_2
  · exact c72_3
  · exact c72_4
  · exact c72_5
  · exact c72_6
  · exact c72_7

theorem cell72 : AccurateOn 8375809 8376320 :=
  cell_of_blocks 8375809 6 8 _ _ (by norm_num) (by norm_num) c72_blk

theorem c71_0 : checkTree posCheckS 6 8376321 = true := by decide +kernel
theorem c71_1 : checkTree posCheckS 6 8376385 = true := by decide +kernel
theorem c71_2 : checkTree posCheckS 6 8376449 = true := by decide +kernel
theorem c71_3 : checkTree posCheckS 6 8376513 = true := by decide +kernel
theorem c71_4 : checkTree posCheckS 6 8376577 = true := by decide +kernel
theorem c71_5 : checkTree posCheckS 6 8376641 = true := by decide +kernel
theorem c71_6 : checkTree posCheckS 6 8376705 = true := by decide +kernel
theorem c71_7 : checkTree posCheckS 6 8376769 = true := by decide +kernel

theorem c71_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8376321 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c71_0
  · exact c71_1
  · exact c71_2
  · exact c71_3
  · exact c71_4
  · exact c71_5
  · exact c71_6
  · exact c71_7

theorem cell71 : AccurateOn 8376321 8376832 :=
  cell_of_blocks 8376321 6 8 _ _ (by norm_num) (by norm_num) c71_blk

theorem c70_0 : checkTree posCheckS 6 8376833 = true := by decide +kernel
theorem c70_1 : checkTree posCheckS 6 8376897 = true := by decide +kernel
theorem c70_2 : checkTree posCheckS 6 8376961 = true := by decide +kernel
theorem c70_3 : checkTree posCheckS 6 8377025 = true := by decide +kernel
theorem c70_4 : checkTree posCheckS 6 8377089 = true := by decide +kernel
theorem c70_5 : checkTree posCheckS 6 8377153 = true := by decide +kernel
theorem c70_6 : checkTree posCheckS 6 8377217 = true := by decide +kernel
theorem c70_7 : checkTree posCheckS 6 8377281 = true := by decide +kernel

theorem c70_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8376833 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c70_0
  · exact c70_1
  · exact c70_2
  · exact c70_3
  · exact c70_4
  · exact c70_5
  · exact c70_6
  · exact c70_7

theorem cell70 : AccurateOn 8376833 8377344 :=
  cell_of_blocks 8376833 6 8 _ _ (by norm_num) (by norm_num) c70_blk

end LP2Spec.M40.G7B
