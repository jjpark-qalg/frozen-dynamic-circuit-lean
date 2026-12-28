/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B07 kernel checks: cids
[61, 60, 59, 58, 57]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per
declaration. Model points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side
only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c61_0 : checkTree posCheckS 6 8381441 = true := by decide +kernel
theorem c61_1 : checkTree posCheckS 6 8381505 = true := by decide +kernel
theorem c61_2 : checkTree posCheckS 6 8381569 = true := by decide +kernel
theorem c61_3 : checkTree posCheckS 6 8381633 = true := by decide +kernel
theorem c61_4 : checkTree posCheckS 6 8381697 = true := by decide +kernel
theorem c61_5 : checkTree posCheckS 6 8381761 = true := by decide +kernel
theorem c61_6 : checkTree posCheckS 6 8381825 = true := by decide +kernel
theorem c61_7 : checkTree posCheckS 6 8381889 = true := by decide +kernel

theorem c61_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8381441 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c61_0
  · exact c61_1
  · exact c61_2
  · exact c61_3
  · exact c61_4
  · exact c61_5
  · exact c61_6
  · exact c61_7

theorem cell61 : AccurateOn 8381441 8381952 :=
  cell_of_blocks 8381441 6 8 _ _ (by norm_num) (by norm_num) c61_blk

theorem c60_0 : checkTree posCheckS 6 8381953 = true := by decide +kernel
theorem c60_1 : checkTree posCheckS 6 8382017 = true := by decide +kernel
theorem c60_2 : checkTree posCheckS 6 8382081 = true := by decide +kernel
theorem c60_3 : checkTree posCheckS 6 8382145 = true := by decide +kernel
theorem c60_4 : checkTree posCheckS 6 8382209 = true := by decide +kernel
theorem c60_5 : checkTree posCheckS 6 8382273 = true := by decide +kernel
theorem c60_6 : checkTree posCheckS 6 8382337 = true := by decide +kernel
theorem c60_7 : checkTree posCheckS 6 8382401 = true := by decide +kernel

theorem c60_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8381953 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c60_0
  · exact c60_1
  · exact c60_2
  · exact c60_3
  · exact c60_4
  · exact c60_5
  · exact c60_6
  · exact c60_7

theorem cell60 : AccurateOn 8381953 8382464 :=
  cell_of_blocks 8381953 6 8 _ _ (by norm_num) (by norm_num) c60_blk

theorem c59_0 : checkTree posCheckS 6 8382465 = true := by decide +kernel
theorem c59_1 : checkTree posCheckS 6 8382529 = true := by decide +kernel
theorem c59_2 : checkTree posCheckS 6 8382593 = true := by decide +kernel
theorem c59_3 : checkTree posCheckS 6 8382657 = true := by decide +kernel
theorem c59_4 : checkTree posCheckS 6 8382721 = true := by decide +kernel
theorem c59_5 : checkTree posCheckS 6 8382785 = true := by decide +kernel
theorem c59_6 : checkTree posCheckS 6 8382849 = true := by decide +kernel
theorem c59_7 : checkTree posCheckS 6 8382913 = true := by decide +kernel

theorem c59_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8382465 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c59_0
  · exact c59_1
  · exact c59_2
  · exact c59_3
  · exact c59_4
  · exact c59_5
  · exact c59_6
  · exact c59_7

theorem cell59 : AccurateOn 8382465 8382976 :=
  cell_of_blocks 8382465 6 8 _ _ (by norm_num) (by norm_num) c59_blk

theorem c58_0 : checkTree posCheckS 6 8382977 = true := by decide +kernel
theorem c58_1 : checkTree posCheckS 6 8383041 = true := by decide +kernel
theorem c58_2 : checkTree posCheckS 6 8383105 = true := by decide +kernel
theorem c58_3 : checkTree posCheckS 6 8383169 = true := by decide +kernel

theorem c58_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8382977 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c58_0
  · exact c58_1
  · exact c58_2
  · exact c58_3

theorem cell58 : AccurateOn 8382977 8383232 :=
  cell_of_blocks 8382977 6 4 _ _ (by norm_num) (by norm_num) c58_blk

theorem c57_0 : checkTree posCheckS 6 8383233 = true := by decide +kernel
theorem c57_1 : checkTree posCheckS 6 8383297 = true := by decide +kernel
theorem c57_2 : checkTree posCheckS 6 8383361 = true := by decide +kernel
theorem c57_3 : checkTree posCheckS 6 8383425 = true := by decide +kernel

theorem c57_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8383233 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c57_0
  · exact c57_1
  · exact c57_2
  · exact c57_3

theorem cell57 : AccurateOn 8383233 8383488 :=
  cell_of_blocks 8383233 6 4 _ _ (by norm_num) (by norm_num) c57_blk

end LP2Spec.M40.G7B
