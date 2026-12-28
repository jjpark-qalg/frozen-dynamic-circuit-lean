/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Band cell cid 75 (|Y| ∈ [8373249, 8374272], 1024 magnitudes) by kernel evaluation of `posCheckS` at
every magnitude (16 declarations × 64 magnitudes, `decide +kernel`). Model points evaluated by the
kernel: 1024 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Near1.Sound
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40

namespace LP2Spec.M40.G7

theorem c75_0 : checkTree posCheckS 6 8373249 = true := by decide +kernel
theorem c75_1 : checkTree posCheckS 6 8373313 = true := by decide +kernel
theorem c75_2 : checkTree posCheckS 6 8373377 = true := by decide +kernel
theorem c75_3 : checkTree posCheckS 6 8373441 = true := by decide +kernel
theorem c75_4 : checkTree posCheckS 6 8373505 = true := by decide +kernel
theorem c75_5 : checkTree posCheckS 6 8373569 = true := by decide +kernel
theorem c75_6 : checkTree posCheckS 6 8373633 = true := by decide +kernel
theorem c75_7 : checkTree posCheckS 6 8373697 = true := by decide +kernel
theorem c75_8 : checkTree posCheckS 6 8373761 = true := by decide +kernel
theorem c75_9 : checkTree posCheckS 6 8373825 = true := by decide +kernel
theorem c75_10 : checkTree posCheckS 6 8373889 = true := by decide +kernel
theorem c75_11 : checkTree posCheckS 6 8373953 = true := by decide +kernel
theorem c75_12 : checkTree posCheckS 6 8374017 = true := by decide +kernel
theorem c75_13 : checkTree posCheckS 6 8374081 = true := by decide +kernel
theorem c75_14 : checkTree posCheckS 6 8374145 = true := by decide +kernel
theorem c75_15 : checkTree posCheckS 6 8374209 = true := by decide +kernel

theorem c75_blk : ∀ i, i < 16 → checkTree posCheckS 6 (8373249 + 64 * i) = true := by
  intro i hi
  interval_cases i
  · exact c75_0
  · exact c75_1
  · exact c75_2
  · exact c75_3
  · exact c75_4
  · exact c75_5
  · exact c75_6
  · exact c75_7
  · exact c75_8
  · exact c75_9
  · exact c75_10
  · exact c75_11
  · exact c75_12
  · exact c75_13
  · exact c75_14
  · exact c75_15

theorem cell75_all : ∀ j, j < 1024 → posCheckS (8373249 + j) = true := by
  intro j hj
  have h := checkTree_spec _ 6 _ (c75_blk (j / 64) (by omega)) (j % 64) (Nat.mod_lt _ (by norm_num))
  rwa [show 8373249 + 64 * (j / 64) + j % 64 = 8373249 + j by omega] at h

theorem cell75 : AccurateOn 8373249 8374272 := by
  intro y hl hh
  exact accurate_of_posCheckS 8373249 1024 cell75_all y (by exact_mod_cast hl) (by push_cast; omega)

end LP2Spec.M40.G7
