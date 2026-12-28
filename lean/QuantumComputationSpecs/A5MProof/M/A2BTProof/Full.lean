/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

PROOF module of `QuantumComputationSpecs/A2BTSpec/Full.lean` (statements copied unchanged). State of
this copy:
* It is derived (`A2BTProof.full_run_of_bwires`) from
  (a) `A2BTProof.body_valid_frame` (`HybAll.lean`, all inputs): the run is valid, wires 0–24 are
      restored and the work wires end 0;
  (b) `A2BTProof.body_b_wires` (`BWires.lean`): wires 25–49 end as `(b + zC y) mod 2^25`; from
      `body_additive` and `body_b0` (`WordFinal.lean`).
* `full_realizes` — proved: derived from `full_run` by the conditional bridge
  `A2BTProof.realizes_of_run` (`A2BTProof/Bridge.lean`).

The program is `translateG body`: the literal circuit body (`G5P2Spec/Body.lean`) under the
translation, compiled by the library. The only premise is on the INPUT: work wires 0 (built into
`inp`; in `full_realizes` it is the library's zero-workspace restriction). `y` and `b` range over
all 2^25 codes each. There is no premise about an intermediate state of the circuit.

* `zC_eq_z40Fin_on_valid` — on the library's valid inputs the new table `zC` (`ZC.lean`) equals the
  integer model `z40Fin`. (`zC` is not defined as `z40Fin`, so this is a statement.)
* `full_run` — for every `y`, `b`: the run of the simulator is valid and the classical map returns
  `y` unchanged, `b ← (b + zC y) mod 2^25`, work wires 0. (`zC` is not defined from `body`, so the
  equality of the circuit table and `zC` is this statement.)
* `full_realizes` — the compiled program satisfies the OFFICIAL predicate `RealizesCleanSubroutine`
  with the OFFICIAL target `arcsinTableUnitary zC`, for the fixed placement `rData`/`rAnc`.

Outside the stated inputs: `RealizesCleanSubroutine` conjugates pre- and post-condition by the
zero-workspace projector (`CleanAncilla.lean:63-71`), so inputs with nonzero work wires are
unconstrained; all 2^50 target basis states are constrained.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.ZC
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.BWires
public import QuantumComputationSpecs.A5MSpec.M.A2BTProof.ZCTable
public import QuantumComputationSpecs.A5MSpec.M.A2BTProof.Bridge

@[expose] public section

open Operator QProg

set_option linter.style.longLine false

namespace A2BTSpec.Full

open LP1Spec G5P1Spec G5P2Spec A2BTSpec
open LP2Spec.M40 (z40Fin)
open QuantumComputation.Specs

/-- **[main] the new table equals the model on every valid input.** -/
theorem zC_eq_z40Fin_on_valid :
    ∀ y : Fin (2 ^ 25), y ∈ arcsinValidInputs 25 → zC y = z40Fin y := by
  exact A2BTProof.zC_eq_z40Fin

/-- **[main] `Full_` run theorem.**  For every 25-bit code `y` (valid or not) and every `b`, with
the work wires 0: the run is valid, `y` is preserved, `b ← (b + zC y) mod 2^25`, the work wires
end 0. -/
theorem full_run (y b : Fin (2 ^ 25)) :
    validG body outZero (inp y.val b.val) = true ∧
      runG body (inp y.val b.val) = inp y.val ((b.val + (zC y).val) % 2 ^ 25) :=
  A2BTProof.full_run_of_bwires A2BTProof.body_b_wires y b

/-- **[main] `Full_` realization theorem.**  The compiled circuit body is an exact clean subroutine for
the official table-addition unitary of `zC` (fixed placement, all inputs with zero workspace). -/
theorem full_realizes :
    RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary zC)
      (translateG (n := N) body).compile := by
  exact A2BTProof.realizes_of_run zC full_run

end A2BTSpec.Full
