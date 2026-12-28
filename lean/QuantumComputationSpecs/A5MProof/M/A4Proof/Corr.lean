/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

`program_realizes` is proved for every disjoint placement:
1. `G2CPS.realizesCleanSubroutine_tree` (the tree form keeps the realization);
2. `G3Lift.realizesCleanSubroutine_of_cleanOn_frame'` (closure with a frame condition instead of a
   covering premise), with
   * clean realization on the placement: `A4Proof.cleanOn_placed` (`CorrAux.lean`),
   * bystander wires: `A4Proof.frame_placed`,
   * work wires end 0 and the target register is permuted by `equalTableAddPerm zC`:
     `A4Proof.closes_placed` (from the fixed-placement run theorem `A2BTSpec.Full.full_run`,
     proof module `A2BTProof.Full`).
No case split on `n` or on the placement; the body is never unfolded.

The statement is the second conjunct of the official `arcsin_correctness`
(`Primitives/Arcsin.lean:122-127`) with
* `p.k = 25` (`QRegister (2 * p.k) n` written `QRegister 50 n`),
* `arcsinAncillas p` written as the literal `58`,
* `arcsinProgram p` replaced by `A4Spec.program` (`A4Spec/Defs.lean`),
* the table `z` fixed to the `A2BTSpec.zC` (`A2BTSpec/ZC.lean`). The predicate
  `RealizesCleanSubroutine` and the target `arcsinTableUnitary` are the official ones, used
  unchanged. The premises are exactly the official quantifiers (`n`, `rData`, `rAnc`, `hdisj`):
  there is no premise `n = 108`, no covering premise, no wire number.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A4Spec.Defs
public import QuantumComputationSpecs.A5MProof.M.A4Proof.CorrAux

@[expose] public section

open Operator QProg

set_option linter.style.longLine false

namespace A4Spec.Corr

open A2BTSpec (zC)
open QuantumComputation.Specs

/-- **[main] `Corr_`: correctness on every placement.**  For every `n` and every disjoint pair of
registers `rData` (50 wires: `b` then `y`) and `rAnc` (58 wires), the compiled placed program is an
exact clean subroutine for the official table-addition unitary of the table `zC`. -/
theorem program_realizes {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n)
    (hdisj : rData.DisjointWires rAnc) :
    RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary zC)
      (program rData rAnc).compile := by
  unfold program
  apply G2CPS.realizesCleanSubroutine_tree
  refine G3Lift.realizesCleanSubroutine_of_cleanOn_frame' rData rAnc hdisj (equalTableAddPerm zC) _
    (G5P1Proof.brun (A4Proof.bodyAt rData rAnc)) (G5P1Spec.wrG (A4Proof.bodyAt rData rAnc))
    (fun β _ x hxD hxA ↦ A4Proof.frame_placed rData rAnc β x hxD hxA)
    (fun β hβ ↦ A4Proof.closes_placed rData rAnc hdisj β hβ)
    (A4Proof.cleanOn_placed rData rAnc hdisj)

end A4Spec.Corr
