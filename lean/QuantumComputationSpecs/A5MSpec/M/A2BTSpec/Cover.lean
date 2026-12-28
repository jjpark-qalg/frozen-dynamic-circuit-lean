/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The target register and the workspace register of the fixed placement cover all 108 wires.

Together with `Layout.hdisj` it says that the placement is a partition of the wires: 50 target wires
+ 58 work wires = 108.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout

@[expose] public section

namespace A2BTSpec

open G5P1Spec (N)

/-- every wire is a target wire or a work wire -/
theorem hcover (w : Wire N) : (∃ i, rData i = w) ∨ (∃ j, rAnc j = w) := by
  have hw : w.val < 108 := w.isLt
  by_cases h : w.val < 50
  · left
    by_cases h2 : w.val < 25
    · refine ⟨⟨25 + w.val, by omega⟩, Fin.ext ?_⟩
      rw [rData_val]
      simp only
      rw [if_neg (by omega)]
      omega
    · refine ⟨⟨w.val - 25, by omega⟩, Fin.ext ?_⟩
      rw [rData_val]
      simp only
      rw [if_pos (by omega)]
      omega
  · right
    refine ⟨⟨w.val - 50, by omega⟩, Fin.ext ?_⟩
    rw [rAnc_val]
    simp only
    omega

end A2BTSpec
