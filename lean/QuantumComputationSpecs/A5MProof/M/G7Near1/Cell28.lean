/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Band cell cid 28 (|Y| ∈ [8388097, 8388160], 64 magnitudes) by kernel evaluation of `posCheckS` at
every magnitude (2 declarations × 32 magnitudes, `decide +kernel`). Model points evaluated by the
kernel: 64 (`z40 A` once per magnitude, positive side only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Near1.Sound
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

open QuantumComputation.Specs LP2Spec.M40

namespace LP2Spec.M40.G7

theorem c28_0 : checkTree posCheckS 5 8388097 = true := by decide +kernel
theorem c28_1 : checkTree posCheckS 5 8388129 = true := by decide +kernel

theorem cell28_all : ∀ j, j < 64 → posCheckS (8388097 + j) = true := by
  intro j hj
  by_cases h : j < 32
  · exact checkTree_spec _ 5 _ c28_0 j (by norm_num; omega)
  · have := checkTree_spec _ 5 _ c28_1 (j - 32) (by norm_num; omega)
    rwa [show 8388129 + (j - 32) = 8388097 + j by omega] at this

theorem cell28 : AccurateOn 8388097 8388160 := by
  intro y hl hh
  exact accurate_of_posCheckS 8388097 64 cell28_all y (by exact_mod_cast hl) (by push_cast; omega)

end LP2Spec.M40.G7
