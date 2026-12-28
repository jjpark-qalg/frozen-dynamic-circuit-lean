/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B08 kernel checks: cids
[56, 55, 54, 53, 52, 51, 50, 49]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes
per declaration. Model points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive
side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c56_0 : checkTree posCheckS 6 8383489 = true := by decide +kernel
theorem c56_1 : checkTree posCheckS 6 8383553 = true := by decide +kernel
theorem c56_2 : checkTree posCheckS 6 8383617 = true := by decide +kernel
theorem c56_3 : checkTree posCheckS 6 8383681 = true := by decide +kernel

theorem c56_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8383489 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c56_0
  · exact c56_1
  · exact c56_2
  · exact c56_3

theorem cell56 : AccurateOn 8383489 8383744 :=
  cell_of_blocks 8383489 6 4 _ _ (by norm_num) (by norm_num) c56_blk

theorem c55_0 : checkTree posCheckS 6 8383745 = true := by decide +kernel
theorem c55_1 : checkTree posCheckS 6 8383809 = true := by decide +kernel
theorem c55_2 : checkTree posCheckS 6 8383873 = true := by decide +kernel
theorem c55_3 : checkTree posCheckS 6 8383937 = true := by decide +kernel

theorem c55_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8383745 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c55_0
  · exact c55_1
  · exact c55_2
  · exact c55_3

theorem cell55 : AccurateOn 8383745 8384000 :=
  cell_of_blocks 8383745 6 4 _ _ (by norm_num) (by norm_num) c55_blk

theorem c54_0 : checkTree posCheckS 6 8384001 = true := by decide +kernel
theorem c54_1 : checkTree posCheckS 6 8384065 = true := by decide +kernel
theorem c54_2 : checkTree posCheckS 6 8384129 = true := by decide +kernel
theorem c54_3 : checkTree posCheckS 6 8384193 = true := by decide +kernel

theorem c54_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8384001 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c54_0
  · exact c54_1
  · exact c54_2
  · exact c54_3

theorem cell54 : AccurateOn 8384001 8384256 :=
  cell_of_blocks 8384001 6 4 _ _ (by norm_num) (by norm_num) c54_blk

theorem c53_0 : checkTree posCheckS 6 8384257 = true := by decide +kernel
theorem c53_1 : checkTree posCheckS 6 8384321 = true := by decide +kernel
theorem c53_2 : checkTree posCheckS 6 8384385 = true := by decide +kernel
theorem c53_3 : checkTree posCheckS 6 8384449 = true := by decide +kernel

theorem c53_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8384257 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c53_0
  · exact c53_1
  · exact c53_2
  · exact c53_3

theorem cell53 : AccurateOn 8384257 8384512 :=
  cell_of_blocks 8384257 6 4 _ _ (by norm_num) (by norm_num) c53_blk

theorem c52_0 : checkTree posCheckS 6 8384513 = true := by decide +kernel
theorem c52_1 : checkTree posCheckS 6 8384577 = true := by decide +kernel
theorem c52_2 : checkTree posCheckS 6 8384641 = true := by decide +kernel
theorem c52_3 : checkTree posCheckS 6 8384705 = true := by decide +kernel

theorem c52_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8384513 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c52_0
  · exact c52_1
  · exact c52_2
  · exact c52_3

theorem cell52 : AccurateOn 8384513 8384768 :=
  cell_of_blocks 8384513 6 4 _ _ (by norm_num) (by norm_num) c52_blk

theorem c51_0 : checkTree posCheckS 6 8384769 = true := by decide +kernel
theorem c51_1 : checkTree posCheckS 6 8384833 = true := by decide +kernel
theorem c51_2 : checkTree posCheckS 6 8384897 = true := by decide +kernel
theorem c51_3 : checkTree posCheckS 6 8384961 = true := by decide +kernel

theorem c51_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8384769 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c51_0
  · exact c51_1
  · exact c51_2
  · exact c51_3

theorem cell51 : AccurateOn 8384769 8385024 :=
  cell_of_blocks 8384769 6 4 _ _ (by norm_num) (by norm_num) c51_blk

theorem c50_0 : checkTree posCheckS 6 8385025 = true := by decide +kernel
theorem c50_1 : checkTree posCheckS 6 8385089 = true := by decide +kernel
theorem c50_2 : checkTree posCheckS 6 8385153 = true := by decide +kernel
theorem c50_3 : checkTree posCheckS 6 8385217 = true := by decide +kernel

theorem c50_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8385025 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c50_0
  · exact c50_1
  · exact c50_2
  · exact c50_3

theorem cell50 : AccurateOn 8385025 8385280 :=
  cell_of_blocks 8385025 6 4 _ _ (by norm_num) (by norm_num) c50_blk

theorem c49_0 : checkTree posCheckS 6 8385281 = true := by decide +kernel
theorem c49_1 : checkTree posCheckS 6 8385345 = true := by decide +kernel
theorem c49_2 : checkTree posCheckS 6 8385409 = true := by decide +kernel
theorem c49_3 : checkTree posCheckS 6 8385473 = true := by decide +kernel

theorem c49_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8385281 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c49_0
  · exact c49_1
  · exact c49_2
  · exact c49_3

theorem cell49 : AccurateOn 8385281 8385536 :=
  cell_of_blocks 8385281 6 4 _ _ (by norm_num) (by norm_num) c49_blk

end LP2Spec.M40.G7B
