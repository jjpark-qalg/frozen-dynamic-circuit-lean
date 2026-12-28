/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B03 kernel checks: cids
[76, 74]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per declaration. Model
points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c76_0 : checkTree posCheckS 6 8372225 = true := by decide +kernel
theorem c76_1 : checkTree posCheckS 6 8372289 = true := by decide +kernel
theorem c76_2 : checkTree posCheckS 6 8372353 = true := by decide +kernel
theorem c76_3 : checkTree posCheckS 6 8372417 = true := by decide +kernel
theorem c76_4 : checkTree posCheckS 6 8372481 = true := by decide +kernel
theorem c76_5 : checkTree posCheckS 6 8372545 = true := by decide +kernel
theorem c76_6 : checkTree posCheckS 6 8372609 = true := by decide +kernel
theorem c76_7 : checkTree posCheckS 6 8372673 = true := by decide +kernel
theorem c76_8 : checkTree posCheckS 6 8372737 = true := by decide +kernel
theorem c76_9 : checkTree posCheckS 6 8372801 = true := by decide +kernel
theorem c76_10 : checkTree posCheckS 6 8372865 = true := by decide +kernel
theorem c76_11 : checkTree posCheckS 6 8372929 = true := by decide +kernel
theorem c76_12 : checkTree posCheckS 6 8372993 = true := by decide +kernel
theorem c76_13 : checkTree posCheckS 6 8373057 = true := by decide +kernel
theorem c76_14 : checkTree posCheckS 6 8373121 = true := by decide +kernel
theorem c76_15 : checkTree posCheckS 6 8373185 = true := by decide +kernel

theorem c76_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8372225 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c76_0
  · exact c76_1
  · exact c76_2
  · exact c76_3
  · exact c76_4
  · exact c76_5
  · exact c76_6
  · exact c76_7
  · exact c76_8
  · exact c76_9
  · exact c76_10
  · exact c76_11
  · exact c76_12
  · exact c76_13
  · exact c76_14
  · exact c76_15

theorem cell76 : AccurateOn 8372225 8373248 :=
  cell_of_blocks 8372225 6 16 _ _ (by norm_num) (by norm_num) c76_blk

theorem c74_0 : checkTree posCheckS 6 8374273 = true := by decide +kernel
theorem c74_1 : checkTree posCheckS 6 8374337 = true := by decide +kernel
theorem c74_2 : checkTree posCheckS 6 8374401 = true := by decide +kernel
theorem c74_3 : checkTree posCheckS 6 8374465 = true := by decide +kernel
theorem c74_4 : checkTree posCheckS 6 8374529 = true := by decide +kernel
theorem c74_5 : checkTree posCheckS 6 8374593 = true := by decide +kernel
theorem c74_6 : checkTree posCheckS 6 8374657 = true := by decide +kernel
theorem c74_7 : checkTree posCheckS 6 8374721 = true := by decide +kernel
theorem c74_8 : checkTree posCheckS 6 8374785 = true := by decide +kernel
theorem c74_9 : checkTree posCheckS 6 8374849 = true := by decide +kernel
theorem c74_10 : checkTree posCheckS 6 8374913 = true := by decide +kernel
theorem c74_11 : checkTree posCheckS 6 8374977 = true := by decide +kernel
theorem c74_12 : checkTree posCheckS 6 8375041 = true := by decide +kernel
theorem c74_13 : checkTree posCheckS 6 8375105 = true := by decide +kernel
theorem c74_14 : checkTree posCheckS 6 8375169 = true := by decide +kernel
theorem c74_15 : checkTree posCheckS 6 8375233 = true := by decide +kernel

theorem c74_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8374273 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c74_0
  · exact c74_1
  · exact c74_2
  · exact c74_3
  · exact c74_4
  · exact c74_5
  · exact c74_6
  · exact c74_7
  · exact c74_8
  · exact c74_9
  · exact c74_10
  · exact c74_11
  · exact c74_12
  · exact c74_13
  · exact c74_14
  · exact c74_15

theorem cell74 : AccurateOn 8374273 8375296 :=
  cell_of_blocks 8374273 6 16 _ _ (by norm_num) (by norm_num) c74_blk

end LP2Spec.M40.G7B
