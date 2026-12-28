/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The three main theorems follow from existing theorems only: `G2CPS.count_tree` (the tree form does not add
gates), `G3Lift.count_mapWires_le'` (renaming wires does not add gates),
`G5P2Spec.Cost.body_count_T` / `body_count_TOFF` (proof module `G5P2Proof/Cost.lean`). No new kernel
computation; the body is never unfolded.

The quantifiers are the ones of the official cost predicate `SatisfiesArcsinSpacetimeBound`
(`Primitives/Arcsin.lean:152-157`): every `n`, `rData`, `rAnc`, WITHOUT `hdisj`. `program_spacetime`
is that predicate's body at `p.k = 25` with `arcsinAncillas p` written as the literal `58`,
`arcsinProgram p` replaced by `A4Spec.program`, `arcsinSpacetime` unfolded (`T count * (2 * p.k +
arcsinAncillas p)`) and the cost constant `491616 = 4552 * 108`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A4Spec.Defs
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Cost
public import QuantumComputationSpecs.A5MSpec.M.G3Lift.LiftCount

@[expose] public section

open Operator QProg

set_option linter.style.longLine false

namespace A4Spec.Cost

/-- **[main] `Cost_` (T).**  On every placement the placed program has at most 4552 `T` gates. -/
theorem program_count_T {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n) :
    (program rData rAnc).count PrimitiveGate.T ≤ 4552 := by
  unfold program
  exact ((G2CPS.count_tree _ _ _).trans (G3Lift.count_mapWires_le' _ _ _)).trans
    G5P2Spec.Cost.body_count_T.le

/-- **[main] `Cost_` (TOFF).**  On every placement the placed program has no primitive `TOFF` gate. -/
theorem program_count_TOFF {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n) :
    (program rData rAnc).count PrimitiveGate.TOFF = 0 := by
  unfold program
  exact Nat.le_zero.mp (((G2CPS.count_tree _ _ _).trans (G3Lift.count_mapWires_le' _ _ _)).trans
    G5P2Spec.Cost.body_count_TOFF.le)

/-- **[main] `Cost_` (official shape).**  The body of the official
`SatisfiesArcsinSpacetimeBound` at `k = 25`, 58 workspace wires and the cost constant 491616. -/
theorem program_spacetime {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n) :
    (program rData rAnc).count PrimitiveGate.TOFF = 0 ∧
      (program rData rAnc).count PrimitiveGate.T * (2 * 25 + 58) ≤ 491616 := by
  refine ⟨program_count_TOFF rData rAnc, ?_⟩
  have h := program_count_T rData rAnc
  omega

end A4Spec.Cost
