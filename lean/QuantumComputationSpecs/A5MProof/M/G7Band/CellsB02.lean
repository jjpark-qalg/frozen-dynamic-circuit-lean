/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B02 kernel checks: cids
[78, 77]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per declaration. Model
points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c78_0 : checkTree posCheckS 6 8370177 = true := by decide +kernel
theorem c78_1 : checkTree posCheckS 6 8370241 = true := by decide +kernel
theorem c78_2 : checkTree posCheckS 6 8370305 = true := by decide +kernel
theorem c78_3 : checkTree posCheckS 6 8370369 = true := by decide +kernel
theorem c78_4 : checkTree posCheckS 6 8370433 = true := by decide +kernel
theorem c78_5 : checkTree posCheckS 6 8370497 = true := by decide +kernel
theorem c78_6 : checkTree posCheckS 6 8370561 = true := by decide +kernel
theorem c78_7 : checkTree posCheckS 6 8370625 = true := by decide +kernel
theorem c78_8 : checkTree posCheckS 6 8370689 = true := by decide +kernel
theorem c78_9 : checkTree posCheckS 6 8370753 = true := by decide +kernel
theorem c78_10 : checkTree posCheckS 6 8370817 = true := by decide +kernel
theorem c78_11 : checkTree posCheckS 6 8370881 = true := by decide +kernel
theorem c78_12 : checkTree posCheckS 6 8370945 = true := by decide +kernel
theorem c78_13 : checkTree posCheckS 6 8371009 = true := by decide +kernel
theorem c78_14 : checkTree posCheckS 6 8371073 = true := by decide +kernel
theorem c78_15 : checkTree posCheckS 6 8371137 = true := by decide +kernel

theorem c78_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8370177 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c78_0
  · exact c78_1
  · exact c78_2
  · exact c78_3
  · exact c78_4
  · exact c78_5
  · exact c78_6
  · exact c78_7
  · exact c78_8
  · exact c78_9
  · exact c78_10
  · exact c78_11
  · exact c78_12
  · exact c78_13
  · exact c78_14
  · exact c78_15

theorem cell78 : AccurateOn 8370177 8371200 :=
  cell_of_blocks 8370177 6 16 _ _ (by norm_num) (by norm_num) c78_blk

theorem c77_0 : checkTree posCheckS 6 8371201 = true := by decide +kernel
theorem c77_1 : checkTree posCheckS 6 8371265 = true := by decide +kernel
theorem c77_2 : checkTree posCheckS 6 8371329 = true := by decide +kernel
theorem c77_3 : checkTree posCheckS 6 8371393 = true := by decide +kernel
theorem c77_4 : checkTree posCheckS 6 8371457 = true := by decide +kernel
theorem c77_5 : checkTree posCheckS 6 8371521 = true := by decide +kernel
theorem c77_6 : checkTree posCheckS 6 8371585 = true := by decide +kernel
theorem c77_7 : checkTree posCheckS 6 8371649 = true := by decide +kernel
theorem c77_8 : checkTree posCheckS 6 8371713 = true := by decide +kernel
theorem c77_9 : checkTree posCheckS 6 8371777 = true := by decide +kernel
theorem c77_10 : checkTree posCheckS 6 8371841 = true := by decide +kernel
theorem c77_11 : checkTree posCheckS 6 8371905 = true := by decide +kernel
theorem c77_12 : checkTree posCheckS 6 8371969 = true := by decide +kernel
theorem c77_13 : checkTree posCheckS 6 8372033 = true := by decide +kernel
theorem c77_14 : checkTree posCheckS 6 8372097 = true := by decide +kernel
theorem c77_15 : checkTree posCheckS 6 8372161 = true := by decide +kernel

theorem c77_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8371201 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c77_0
  · exact c77_1
  · exact c77_2
  · exact c77_3
  · exact c77_4
  · exact c77_5
  · exact c77_6
  · exact c77_7
  · exact c77_8
  · exact c77_9
  · exact c77_10
  · exact c77_11
  · exact c77_12
  · exact c77_13
  · exact c77_14
  · exact c77_15

theorem cell77 : AccurateOn 8371201 8372224 :=
  cell_of_blocks 8371201 6 16 _ _ (by norm_num) (by norm_num) c77_blk

end LP2Spec.M40.G7B
