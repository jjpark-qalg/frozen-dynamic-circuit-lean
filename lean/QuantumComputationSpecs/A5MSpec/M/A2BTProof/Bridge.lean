/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The **conditional bridge** from a pointwise run statement to the library predicate
`RealizesCleanSubroutine`, for the fixed placement of A2BT.

`realizes_of_run z hrun`: IF for every `y`, `b` the run of the simulator on `inp y b` is valid and
returns `inp y ((b + z y) mod 2^25)` (this is literally the statement of `Full.full_run` for `z =
zC`), THEN the compiled circuit body satisfies `RealizesCleanSubroutine rData rAnc hdisj
(arcsinTableUnitary z)`. The hypothesis `hrun` is NOT proved here.

Ingredients (all proved elsewhere): `G5P2Spec.Close.body_closed` (`G5P2Proof/Close.lean`),
`LP1Proof.realizesWithDebt_restrict` (`LP1Proof/Pieces.lean`),
`LP1Spec.realizesCleanSubroutine_of_cleanOn` (`LP1Proof/Debt.lean`), and the placement facts
`inp_rData`, `inp_rAnc`, `hcover` of `A2BTSpec`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Cover
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Close
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Pieces

@[expose] public section

open Operator QProg

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P2Spec A2BTSpec
open QuantumComputation.Specs

/-- the bits of the local index of a register are the bits on its wires -/
theorem basisBits_localIdx {k : ℕ} (r : QRegister k N) (γ : BitAssignment N) :
    basisBits k (localIdx r γ) = fun i ↦ γ (r i) := by
  simp [localIdx]

/-- on `inp y b` the target register reads the index whose split is `(y, b)` -/
theorem localIdx_inp (y b : Fin (2 ^ 25)) :
    localIdx rData (inp y.val b.val) = (splitEqualBasisEquiv 25).symm (y, b) := by
  apply (basisBits (2 * 25)).injective
  funext i
  rw [← inp_rData]
  exact congrFun (basisBits_localIdx rData _) i

/-- every bit assignment with zero work wires is `inp y b`, with `(y, b)` the split of its target index -/
theorem eq_inp (β : BitAssignment N) (hβ : ∀ j, β (rAnc j) = 0) :
    β = inp (splitEqualBasisEquiv 25 (localIdx rData β)).1.val
      (splitEqualBasisEquiv 25 (localIdx rData β)).2.val := by
  funext w
  rcases hcover w with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [inp_rData, Prod.mk.eta, Equiv.symm_apply_apply]
    exact (congrFun (basisBits_localIdx rData β) i).symm
  · rw [hβ, inp_rAnc]

/-- the table permutation on a split index -/
theorem equalTableAddPerm_symm (z : Fin (2 ^ 25) → Fin (2 ^ 25)) (y b : Fin (2 ^ 25)) :
    equalTableAddPerm z ((splitEqualBasisEquiv 25).symm (y, b)) =
      (splitEqualBasisEquiv 25).symm (y, b + z y) := by
  simp [equalTableAddPerm, addRightShear, Equiv.prodShear]

/-- **Conditional bridge (clean realization on the zero-workspace inputs).**  If every `inp y b` is a
valid input of the simulator, the translated body realizes `runG body` cleanly on the inputs
with zero work wires. -/
theorem cleanOn_of_valid
    (hval : ∀ y b : Fin (2 ^ 25), validG body outZero (inp y.val b.val) = true) :
    RealizesCleanOn (translateG (n := N) body) (fun β ↦ ∀ j, β (rAnc j) = 0) (runG body)
      (wrG body) := by
  refine LP1Proof.realizesWithDebt_restrict G5P2Spec.Close.body_closed.1 ?_
    G5P2Spec.Close.body_closed.2
  intro β hβ
  rw [eq_inp β hβ]
  exact hval _ _

/-- **Conditional bridge to the official predicate.**  From the pointwise run statement for a table
`z` (hypothesis, not proved here) to `RealizesCleanSubroutine … (arcsinTableUnitary z)`. -/
theorem realizes_of_run (z : Fin (2 ^ 25) → Fin (2 ^ 25))
    (hrun : ∀ y b : Fin (2 ^ 25),
      validG body outZero (inp y.val b.val) = true ∧
        runG body (inp y.val b.val) = inp y.val ((b.val + (z y).val) % 2 ^ 25)) :
    RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary z)
      (translateG (n := N) body).compile := by
  refine realizesCleanSubroutine_of_cleanOn rData rAnc hdisj hcover (equalTableAddPerm z) _
    (runG body) (wrG body) ?_ (cleanOn_of_valid fun y b ↦ (hrun y b).1)
  intro β hβ
  rw [eq_inp β hβ]
  generalize (splitEqualBasisEquiv 25 (localIdx rData β)).1 = y
  generalize (splitEqualBasisEquiv 25 (localIdx rData β)).2 = b
  rw [(hrun y b).2]
  have hb' : (b.val + (z y).val) % 2 ^ 25 = (b + z y).val := (Fin.val_add b (z y)).symm
  rw [hb']
  refine ⟨fun j ↦ inp_rAnc _ _ j, ?_⟩
  rw [localIdx_inp, localIdx_inp, equalTableAddPerm_symm]

end A2BTProof

#print axioms A2BTProof.cleanOn_of_valid
#print axioms A2BTProof.realizes_of_run
