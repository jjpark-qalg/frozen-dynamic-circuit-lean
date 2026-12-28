/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B06 kernel checks: cids
[65, 64, 63, 62]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per declaration.
Model points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c65_0 : checkTree posCheckS 6 8379393 = true := by decide +kernel
theorem c65_1 : checkTree posCheckS 6 8379457 = true := by decide +kernel
theorem c65_2 : checkTree posCheckS 6 8379521 = true := by decide +kernel
theorem c65_3 : checkTree posCheckS 6 8379585 = true := by decide +kernel
theorem c65_4 : checkTree posCheckS 6 8379649 = true := by decide +kernel
theorem c65_5 : checkTree posCheckS 6 8379713 = true := by decide +kernel
theorem c65_6 : checkTree posCheckS 6 8379777 = true := by decide +kernel
theorem c65_7 : checkTree posCheckS 6 8379841 = true := by decide +kernel

theorem c65_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8379393 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c65_0
  · exact c65_1
  · exact c65_2
  · exact c65_3
  · exact c65_4
  · exact c65_5
  · exact c65_6
  · exact c65_7

theorem cell65 : AccurateOn 8379393 8379904 :=
  cell_of_blocks 8379393 6 8 _ _ (by norm_num) (by norm_num) c65_blk

theorem c64_0 : checkTree posCheckS 6 8379905 = true := by decide +kernel
theorem c64_1 : checkTree posCheckS 6 8379969 = true := by decide +kernel
theorem c64_2 : checkTree posCheckS 6 8380033 = true := by decide +kernel
theorem c64_3 : checkTree posCheckS 6 8380097 = true := by decide +kernel
theorem c64_4 : checkTree posCheckS 6 8380161 = true := by decide +kernel
theorem c64_5 : checkTree posCheckS 6 8380225 = true := by decide +kernel
theorem c64_6 : checkTree posCheckS 6 8380289 = true := by decide +kernel
theorem c64_7 : checkTree posCheckS 6 8380353 = true := by decide +kernel

theorem c64_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8379905 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c64_0
  · exact c64_1
  · exact c64_2
  · exact c64_3
  · exact c64_4
  · exact c64_5
  · exact c64_6
  · exact c64_7

theorem cell64 : AccurateOn 8379905 8380416 :=
  cell_of_blocks 8379905 6 8 _ _ (by norm_num) (by norm_num) c64_blk

theorem c63_0 : checkTree posCheckS 6 8380417 = true := by decide +kernel
theorem c63_1 : checkTree posCheckS 6 8380481 = true := by decide +kernel
theorem c63_2 : checkTree posCheckS 6 8380545 = true := by decide +kernel
theorem c63_3 : checkTree posCheckS 6 8380609 = true := by decide +kernel
theorem c63_4 : checkTree posCheckS 6 8380673 = true := by decide +kernel
theorem c63_5 : checkTree posCheckS 6 8380737 = true := by decide +kernel
theorem c63_6 : checkTree posCheckS 6 8380801 = true := by decide +kernel
theorem c63_7 : checkTree posCheckS 6 8380865 = true := by decide +kernel

theorem c63_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8380417 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c63_0
  · exact c63_1
  · exact c63_2
  · exact c63_3
  · exact c63_4
  · exact c63_5
  · exact c63_6
  · exact c63_7

theorem cell63 : AccurateOn 8380417 8380928 :=
  cell_of_blocks 8380417 6 8 _ _ (by norm_num) (by norm_num) c63_blk

theorem c62_0 : checkTree posCheckS 6 8380929 = true := by decide +kernel
theorem c62_1 : checkTree posCheckS 6 8380993 = true := by decide +kernel
theorem c62_2 : checkTree posCheckS 6 8381057 = true := by decide +kernel
theorem c62_3 : checkTree posCheckS 6 8381121 = true := by decide +kernel
theorem c62_4 : checkTree posCheckS 6 8381185 = true := by decide +kernel
theorem c62_5 : checkTree posCheckS 6 8381249 = true := by decide +kernel
theorem c62_6 : checkTree posCheckS 6 8381313 = true := by decide +kernel
theorem c62_7 : checkTree posCheckS 6 8381377 = true := by decide +kernel

theorem c62_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8380929 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c62_0
  · exact c62_1
  · exact c62_2
  · exact c62_3
  · exact c62_4
  · exact c62_5
  · exact c62_6
  · exact c62_7

theorem cell62 : AccurateOn 8380929 8381440 :=
  cell_of_blocks 8380929 6 8 _ _ (by norm_num) (by norm_num) c62_blk

end LP2Spec.M40.G7B
