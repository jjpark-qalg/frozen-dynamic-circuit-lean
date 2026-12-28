/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B01 kernel checks: cids
[80, 79]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per declaration. Model
points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c80_0 : checkTree posCheckS 6 8368129 = true := by decide +kernel
theorem c80_1 : checkTree posCheckS 6 8368193 = true := by decide +kernel
theorem c80_2 : checkTree posCheckS 6 8368257 = true := by decide +kernel
theorem c80_3 : checkTree posCheckS 6 8368321 = true := by decide +kernel
theorem c80_4 : checkTree posCheckS 6 8368385 = true := by decide +kernel
theorem c80_5 : checkTree posCheckS 6 8368449 = true := by decide +kernel
theorem c80_6 : checkTree posCheckS 6 8368513 = true := by decide +kernel
theorem c80_7 : checkTree posCheckS 6 8368577 = true := by decide +kernel
theorem c80_8 : checkTree posCheckS 6 8368641 = true := by decide +kernel
theorem c80_9 : checkTree posCheckS 6 8368705 = true := by decide +kernel
theorem c80_10 : checkTree posCheckS 6 8368769 = true := by decide +kernel
theorem c80_11 : checkTree posCheckS 6 8368833 = true := by decide +kernel
theorem c80_12 : checkTree posCheckS 6 8368897 = true := by decide +kernel
theorem c80_13 : checkTree posCheckS 6 8368961 = true := by decide +kernel
theorem c80_14 : checkTree posCheckS 6 8369025 = true := by decide +kernel
theorem c80_15 : checkTree posCheckS 6 8369089 = true := by decide +kernel

theorem c80_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8368129 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c80_0
  · exact c80_1
  · exact c80_2
  · exact c80_3
  · exact c80_4
  · exact c80_5
  · exact c80_6
  · exact c80_7
  · exact c80_8
  · exact c80_9
  · exact c80_10
  · exact c80_11
  · exact c80_12
  · exact c80_13
  · exact c80_14
  · exact c80_15

theorem cell80 : AccurateOn 8368129 8369152 :=
  cell_of_blocks 8368129 6 16 _ _ (by norm_num) (by norm_num) c80_blk

theorem c79_0 : checkTree posCheckS 6 8369153 = true := by decide +kernel
theorem c79_1 : checkTree posCheckS 6 8369217 = true := by decide +kernel
theorem c79_2 : checkTree posCheckS 6 8369281 = true := by decide +kernel
theorem c79_3 : checkTree posCheckS 6 8369345 = true := by decide +kernel
theorem c79_4 : checkTree posCheckS 6 8369409 = true := by decide +kernel
theorem c79_5 : checkTree posCheckS 6 8369473 = true := by decide +kernel
theorem c79_6 : checkTree posCheckS 6 8369537 = true := by decide +kernel
theorem c79_7 : checkTree posCheckS 6 8369601 = true := by decide +kernel
theorem c79_8 : checkTree posCheckS 6 8369665 = true := by decide +kernel
theorem c79_9 : checkTree posCheckS 6 8369729 = true := by decide +kernel
theorem c79_10 : checkTree posCheckS 6 8369793 = true := by decide +kernel
theorem c79_11 : checkTree posCheckS 6 8369857 = true := by decide +kernel
theorem c79_12 : checkTree posCheckS 6 8369921 = true := by decide +kernel
theorem c79_13 : checkTree posCheckS 6 8369985 = true := by decide +kernel
theorem c79_14 : checkTree posCheckS 6 8370049 = true := by decide +kernel
theorem c79_15 : checkTree posCheckS 6 8370113 = true := by decide +kernel

theorem c79_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8369153 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c79_0
  · exact c79_1
  · exact c79_2
  · exact c79_3
  · exact c79_4
  · exact c79_5
  · exact c79_6
  · exact c79_7
  · exact c79_8
  · exact c79_9
  · exact c79_10
  · exact c79_11
  · exact c79_12
  · exact c79_13
  · exact c79_14
  · exact c79_15

theorem cell79 : AccurateOn 8369153 8370176 :=
  cell_of_blocks 8369153 6 16 _ _ (by norm_num) (by norm_num) c79_blk

end LP2Spec.M40.G7B
