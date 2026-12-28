/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Bundle B05 kernel checks: cids
[69, 68, 67, 66]. `checkTree posCheckS d lo` by `decide +kernel`, <= 64 magnitudes per declaration.
Model points evaluated by the kernel: 2048 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Band.Glue

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

theorem c69_0 : checkTree posCheckS 6 8377345 = true := by decide +kernel
theorem c69_1 : checkTree posCheckS 6 8377409 = true := by decide +kernel
theorem c69_2 : checkTree posCheckS 6 8377473 = true := by decide +kernel
theorem c69_3 : checkTree posCheckS 6 8377537 = true := by decide +kernel
theorem c69_4 : checkTree posCheckS 6 8377601 = true := by decide +kernel
theorem c69_5 : checkTree posCheckS 6 8377665 = true := by decide +kernel
theorem c69_6 : checkTree posCheckS 6 8377729 = true := by decide +kernel
theorem c69_7 : checkTree posCheckS 6 8377793 = true := by decide +kernel

theorem c69_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8377345 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c69_0
  · exact c69_1
  · exact c69_2
  · exact c69_3
  · exact c69_4
  · exact c69_5
  · exact c69_6
  · exact c69_7

theorem cell69 : AccurateOn 8377345 8377856 :=
  cell_of_blocks 8377345 6 8 _ _ (by norm_num) (by norm_num) c69_blk

theorem c68_0 : checkTree posCheckS 6 8377857 = true := by decide +kernel
theorem c68_1 : checkTree posCheckS 6 8377921 = true := by decide +kernel
theorem c68_2 : checkTree posCheckS 6 8377985 = true := by decide +kernel
theorem c68_3 : checkTree posCheckS 6 8378049 = true := by decide +kernel
theorem c68_4 : checkTree posCheckS 6 8378113 = true := by decide +kernel
theorem c68_5 : checkTree posCheckS 6 8378177 = true := by decide +kernel
theorem c68_6 : checkTree posCheckS 6 8378241 = true := by decide +kernel
theorem c68_7 : checkTree posCheckS 6 8378305 = true := by decide +kernel

theorem c68_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8377857 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c68_0
  · exact c68_1
  · exact c68_2
  · exact c68_3
  · exact c68_4
  · exact c68_5
  · exact c68_6
  · exact c68_7

theorem cell68 : AccurateOn 8377857 8378368 :=
  cell_of_blocks 8377857 6 8 _ _ (by norm_num) (by norm_num) c68_blk

theorem c67_0 : checkTree posCheckS 6 8378369 = true := by decide +kernel
theorem c67_1 : checkTree posCheckS 6 8378433 = true := by decide +kernel
theorem c67_2 : checkTree posCheckS 6 8378497 = true := by decide +kernel
theorem c67_3 : checkTree posCheckS 6 8378561 = true := by decide +kernel
theorem c67_4 : checkTree posCheckS 6 8378625 = true := by decide +kernel
theorem c67_5 : checkTree posCheckS 6 8378689 = true := by decide +kernel
theorem c67_6 : checkTree posCheckS 6 8378753 = true := by decide +kernel
theorem c67_7 : checkTree posCheckS 6 8378817 = true := by decide +kernel

theorem c67_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8378369 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c67_0
  · exact c67_1
  · exact c67_2
  · exact c67_3
  · exact c67_4
  · exact c67_5
  · exact c67_6
  · exact c67_7

theorem cell67 : AccurateOn 8378369 8378880 :=
  cell_of_blocks 8378369 6 8 _ _ (by norm_num) (by norm_num) c67_blk

theorem c66_0 : checkTree posCheckS 6 8378881 = true := by decide +kernel
theorem c66_1 : checkTree posCheckS 6 8378945 = true := by decide +kernel
theorem c66_2 : checkTree posCheckS 6 8379009 = true := by decide +kernel
theorem c66_3 : checkTree posCheckS 6 8379073 = true := by decide +kernel
theorem c66_4 : checkTree posCheckS 6 8379137 = true := by decide +kernel
theorem c66_5 : checkTree posCheckS 6 8379201 = true := by decide +kernel
theorem c66_6 : checkTree posCheckS 6 8379265 = true := by decide +kernel
theorem c66_7 : checkTree posCheckS 6 8379329 = true := by decide +kernel

theorem c66_blk : ∀ i, i < 8 → checkTree posCheckS 6 (8378881 + 2 ^ 6 * i) = true := by
  intro i hi
  interval_cases i
  · exact c66_0
  · exact c66_1
  · exact c66_2
  · exact c66_3
  · exact c66_4
  · exact c66_5
  · exact c66_6
  · exact c66_7

theorem cell66 : AccurateOn 8378881 8379392 :=
  cell_of_blocks 8378881 6 8 _ _ (by norm_num) (by norm_num) c66_blk

end LP2Spec.M40.G7B
