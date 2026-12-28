/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B09 kernel checks: cids
[48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36]. `checkTree posCheckS d lo` by `decide
+kernel`, <= 64 magnitudes per declaration. Model points evaluated by the kernel: 2048 (`z40 A` once
per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c48_0 : checkTree posCheckS 6 8385537 = true := by decide +kernel
theorem c48_1 : checkTree posCheckS 6 8385601 = true := by decide +kernel
theorem c48_2 : checkTree posCheckS 6 8385665 = true := by decide +kernel
theorem c48_3 : checkTree posCheckS 6 8385729 = true := by decide +kernel

theorem c48_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8385537 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c48_0
  · exact c48_1
  · exact c48_2
  · exact c48_3

theorem cell48 : AccurateOn 8385537 8385792 :=
  cell_of_blocks 8385537 6 4 _ _ (by norm_num) (by norm_num) c48_blk

theorem c47_0 : checkTree posCheckS 6 8385793 = true := by decide +kernel
theorem c47_1 : checkTree posCheckS 6 8385857 = true := by decide +kernel
theorem c47_2 : checkTree posCheckS 6 8385921 = true := by decide +kernel
theorem c47_3 : checkTree posCheckS 6 8385985 = true := by decide +kernel

theorem c47_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8385793 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c47_0
  · exact c47_1
  · exact c47_2
  · exact c47_3

theorem cell47 : AccurateOn 8385793 8386048 :=
  cell_of_blocks 8385793 6 4 _ _ (by norm_num) (by norm_num) c47_blk

theorem c46_0 : checkTree posCheckS 6 8386049 = true := by decide +kernel
theorem c46_1 : checkTree posCheckS 6 8386113 = true := by decide +kernel
theorem c46_2 : checkTree posCheckS 6 8386177 = true := by decide +kernel
theorem c46_3 : checkTree posCheckS 6 8386241 = true := by decide +kernel

theorem c46_blk : ∀ i, i < 4 → checkTree posCheckS 6 (8386049 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c46_0
  · exact c46_1
  · exact c46_2
  · exact c46_3

theorem cell46 : AccurateOn 8386049 8386304 :=
  cell_of_blocks 8386049 6 4 _ _ (by norm_num) (by norm_num) c46_blk

theorem c45_0 : checkTree posCheckS 6 8386305 = true := by decide +kernel
theorem c45_1 : checkTree posCheckS 6 8386369 = true := by decide +kernel

theorem c45_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8386305 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c45_0
  · exact c45_1

theorem cell45 : AccurateOn 8386305 8386432 :=
  cell_of_blocks 8386305 6 2 _ _ (by norm_num) (by norm_num) c45_blk

theorem c44_0 : checkTree posCheckS 6 8386433 = true := by decide +kernel
theorem c44_1 : checkTree posCheckS 6 8386497 = true := by decide +kernel

theorem c44_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8386433 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c44_0
  · exact c44_1

theorem cell44 : AccurateOn 8386433 8386560 :=
  cell_of_blocks 8386433 6 2 _ _ (by norm_num) (by norm_num) c44_blk

theorem c43_0 : checkTree posCheckS 6 8386561 = true := by decide +kernel
theorem c43_1 : checkTree posCheckS 6 8386625 = true := by decide +kernel

theorem c43_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8386561 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c43_0
  · exact c43_1

theorem cell43 : AccurateOn 8386561 8386688 :=
  cell_of_blocks 8386561 6 2 _ _ (by norm_num) (by norm_num) c43_blk

theorem c42_0 : checkTree posCheckS 6 8386689 = true := by decide +kernel
theorem c42_1 : checkTree posCheckS 6 8386753 = true := by decide +kernel

theorem c42_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8386689 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c42_0
  · exact c42_1

theorem cell42 : AccurateOn 8386689 8386816 :=
  cell_of_blocks 8386689 6 2 _ _ (by norm_num) (by norm_num) c42_blk

theorem c41_0 : checkTree posCheckS 6 8386817 = true := by decide +kernel
theorem c41_1 : checkTree posCheckS 6 8386881 = true := by decide +kernel

theorem c41_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8386817 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c41_0
  · exact c41_1

theorem cell41 : AccurateOn 8386817 8386944 :=
  cell_of_blocks 8386817 6 2 _ _ (by norm_num) (by norm_num) c41_blk

theorem c40_0 : checkTree posCheckS 6 8386945 = true := by decide +kernel
theorem c40_1 : checkTree posCheckS 6 8387009 = true := by decide +kernel

theorem c40_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8386945 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c40_0
  · exact c40_1

theorem cell40 : AccurateOn 8386945 8387072 :=
  cell_of_blocks 8386945 6 2 _ _ (by norm_num) (by norm_num) c40_blk

theorem c39_0 : checkTree posCheckS 6 8387073 = true := by decide +kernel
theorem c39_1 : checkTree posCheckS 6 8387137 = true := by decide +kernel

theorem c39_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8387073 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c39_0
  · exact c39_1

theorem cell39 : AccurateOn 8387073 8387200 :=
  cell_of_blocks 8387073 6 2 _ _ (by norm_num) (by norm_num) c39_blk

theorem c38_0 : checkTree posCheckS 6 8387201 = true := by decide +kernel
theorem c38_1 : checkTree posCheckS 6 8387265 = true := by decide +kernel

theorem c38_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8387201 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c38_0
  · exact c38_1

theorem cell38 : AccurateOn 8387201 8387328 :=
  cell_of_blocks 8387201 6 2 _ _ (by norm_num) (by norm_num) c38_blk

theorem c37_0 : checkTree posCheckS 6 8387329 = true := by decide +kernel
theorem c37_1 : checkTree posCheckS 6 8387393 = true := by decide +kernel

theorem c37_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8387329 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c37_0
  · exact c37_1

theorem cell37 : AccurateOn 8387329 8387456 :=
  cell_of_blocks 8387329 6 2 _ _ (by norm_num) (by norm_num) c37_blk

theorem c36_0 : checkTree posCheckS 6 8387457 = true := by decide +kernel
theorem c36_1 : checkTree posCheckS 6 8387521 = true := by decide +kernel

theorem c36_blk : ∀ i, i < 2 → checkTree posCheckS 6 (8387457 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c36_0
  · exact c36_1

theorem cell36 : AccurateOn 8387457 8387584 :=
  cell_of_blocks 8387457 6 2 _ _ (by norm_num) (by norm_num) c36_blk

end LP2Spec.M40.G7B
