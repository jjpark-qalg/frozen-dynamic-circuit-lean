/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Lean-checked "analytic interval proof" instance (variant 2) on cell 341, |Y| ∈ [1, 1024]: ONE
interval certificate (Qa = 2, Qb = 1024, i.e. g = z − A ∈ [0, 1]); the pointwise part is 16 depth-6
declarations (model output + two comparisons, no sine series).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Cell341

@[expose] public section

open QuantumComputation.Specs

namespace LP2Spec.M40.Pf

theorem iv341_ends : iv2Ends 1 1024 2 1024 = true := by decide +kernel

theorem iv341_0 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 0) = true := by decide +kernel
theorem iv341_1 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 1) = true := by decide +kernel
theorem iv341_2 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 2) = true := by decide +kernel
theorem iv341_3 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 3) = true := by decide +kernel
theorem iv341_4 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 4) = true := by decide +kernel
theorem iv341_5 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 5) = true := by decide +kernel
theorem iv341_6 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 6) = true := by decide +kernel
theorem iv341_7 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 7) = true := by decide +kernel
theorem iv341_8 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 8) = true := by decide +kernel
theorem iv341_9 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 9) = true := by decide +kernel
theorem iv341_10 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 10) = true := by decide +kernel
theorem iv341_11 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 11) = true := by decide +kernel
theorem iv341_12 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 12) = true := by decide +kernel
theorem iv341_13 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 13) = true := by decide +kernel
theorem iv341_14 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 14) = true := by decide +kernel
theorem iv341_15 : checkTree (iv2Pt341 1 1024 2 1024) 6 (1 + 64 * 15) = true := by decide +kernel

theorem iv341_pts : ∀ j, j < 1024 → iv2Pt341 1 1024 2 1024 (1 + j) = true :=
  tree16' _ _ iv341_0 iv341_1 iv341_2 iv341_3 iv341_4 iv341_5 iv341_6 iv341_7 iv341_8 iv341_9 iv341_10 iv341_11 iv341_12 iv341_13 iv341_14 iv341_15 

/-- accuracy (official predicate) on |Y| ∈ [1, 1024] by one interval certificate -/
theorem demo341 : ∀ y : Fin (2 ^ 25), (1 : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ 1024 →
    SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  apply accurate_of_iv2 1 1024 2 1024 iv341_ends
  intro A ha hb
  rw [iv2Pt_341 _ _ _ _ _ (by omega) (by omega)]
  have := iv341_pts (A - 1) (by omega)
  rwa [show 1 + (A - 1) = A by omega] at this

end LP2Spec.M40.Pf
