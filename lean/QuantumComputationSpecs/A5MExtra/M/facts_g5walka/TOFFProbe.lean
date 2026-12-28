/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Refutation 3 of the paper: `block_count_TOFF_false` proves the negation of `block_count_TOFF`.
The counterexample is a single `CCX` that no reset of its target precedes.
Refutation 4 (`naiveG5'_false`) is in `A5MSpec/M/G3Lift/Solution.lean`.
-/
import QuantumComputationSpecs.A5MExtra.M.G5WalkSpec.Blocks

open Operator Matrix QProg HermitianMat
open LP1Spec G5WalkSpec G5WalkSpec.Blocks

/-- a lone `CCX` (no preceding `R` on its target) -/
def l0 : List GInstr := [GInstr.base (KInstr.ccx 0 1 2)]

theorem l0_wf : BlockWF l0 := by
  intro i hi
  simp only [l0, List.mem_singleton] at hi
  subst hi
  decide

theorem l0_toff : (translateG (n := N) l0).count PrimitiveGate.TOFF = 1 := by
  decide

theorem block_count_TOFF_false :
    ¬ ∀ l : List GInstr, BlockWF l → (translateG (n := N) l).count PrimitiveGate.TOFF = 0 := by
  intro h
  have h1 := h l0 l0_wf
  rw [l0_toff] at h1
  exact absurd h1 (by decide)

#print axioms block_count_TOFF_false
