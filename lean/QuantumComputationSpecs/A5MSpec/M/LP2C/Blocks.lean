/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The block check of cell 334, kernel-evaluated once per block `j < 1024` (64 magnitudes each). Each
`blk334 j` evaluates the inner rows `sdRows 56 j` and the 10 high outer rows (`Hb j`) once, and the
4 polynomial end checks of `blkOK`; it evaluates no model output `zMag`/`gOut` at any input.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2C.Cell334
public import QuantumComputationSpecs.A5MSpec.M.LP2C.Analytic

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.C

def blk334 (j : ℕ) : Bool :=
  decide (-2048 ≤ Mb j) && decide (Mb j ≤ -1025) && decide (100 ≤ Hb j) && decide (Hb j ≤ 1000000) &&
    blkOK (917504 - 64 * (j : ℤ)) (Hb j)

theorem chk_00 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 0) = true := by decide +kernel

theorem chk_01 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 1) = true := by decide +kernel

theorem chk_02 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 2) = true := by decide +kernel

theorem chk_03 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 3) = true := by decide +kernel

theorem chk_04 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 4) = true := by decide +kernel

theorem chk_05 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 5) = true := by decide +kernel

theorem chk_06 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 6) = true := by decide +kernel

theorem chk_07 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 7) = true := by decide +kernel

theorem chk_08 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 8) = true := by decide +kernel

theorem chk_09 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 9) = true := by decide +kernel

theorem chk_10 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 10) = true := by decide +kernel

theorem chk_11 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 11) = true := by decide +kernel

theorem chk_12 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 12) = true := by decide +kernel

theorem chk_13 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 13) = true := by decide +kernel

theorem chk_14 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 14) = true := by decide +kernel

theorem chk_15 : LP2Spec.M40.checkTree blk334 6 (0 + 64 * 15) = true := by decide +kernel

theorem blk334_all : ∀ j, j < 1024 → blk334 j = true := by
  have := Pf.tree16' blk334 0 chk_00 chk_01 chk_02 chk_03 chk_04 chk_05 chk_06 chk_07 chk_08 chk_09 chk_10 chk_11 chk_12 chk_13 chk_14 chk_15
  intro j hj
  simpa using this j hj

end LP2Spec.M40.C
