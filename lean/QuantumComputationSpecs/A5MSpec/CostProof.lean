/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

`a5q_cost` has the statement of `A5Q.arcsin_k25_const_cost` (`A5Q/Statement.lean`). The proof is the
proof of `A5Q.Solution.arcsin_k25_const_cost` with `A5K.arcsin_k25_const_cost` replaced by its own
proof term `A4Spec.Cost.program_spacetime` (`A5K/Solution.lean`), so that the heavy correctness
closure (`A5K.Solution` → `A4Proof.Corr` → `A2BTProof.HybCases*`) is not imported.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A5Q.Defs
public import QuantumComputationSpecs.A5MSpec.M.A4Proof.Cost

@[expose] public section

open Operator QProg
open QuantumComputation.Specs

set_option linter.style.longLine false

namespace A5MSpec.CostProof

open A5Q

/-- Same statement as `A5Q.arcsin_k25_const_cost`. -/
theorem a5q_cost : SatisfiesArcsinSpacetimeBound .k25 arcsinK25ConstCost := by
  intro n rData rAnc
  have hc : ArcsinPrec.k25.k = 25 ∧ 1.25e-7 ≤ ArcsinPrec.k25.eps := ⟨rfl, le_rfl⟩
  have hA : arcsinAncillas .k25 = 58 := by unfold arcsinAncillas; exact if_pos hc
  have hprog : arcsinProgram .k25 rData rAnc = A4Spec.program rData (castReg hA rAnc) := by
    unfold arcsinProgram
    rw [dif_pos hc]
    rfl
  obtain ⟨h1, h2⟩ := A4Spec.Cost.program_spacetime rData (castReg hA rAnc)
  have hq : 2 * ArcsinPrec.k25.k + arcsinAncillas .k25 = 2 * ArcsinPrec.k25.k + 58 := by rw [hA]
  refine ⟨?_, ?_⟩
  · rw [hprog]; exact h1
  · show (arcsinProgram .k25 rData rAnc).count PrimitiveGate.T *
        (2 * ArcsinPrec.k25.k + arcsinAncillas .k25) ≤ 491616
    rw [hq, hprog]
    exact h2

end A5MSpec.CostProof

#print axioms A5MSpec.CostProof.a5q_cost
