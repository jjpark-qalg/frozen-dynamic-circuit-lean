/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The program: the circuit body, placed on arbitrary registers, in the
single-classical-variable tree form. No theorem in this file.

`program rData rAnc` is built from existing definitions only, in this order:

1. `translateG (n := N) body` — the literal circuit body (`G5P2Spec/Body.lean`) under the
   translation (`G5P1Spec/GKmb.lean`), on `N = 108` wires, store variables in `ℕ`. The translation
   is done ONCE, on the 108 wires of the kmx text, so that the pairing rules and the `wire?` checks
   of the translation do not depend on the placement.
2. `G3Lift.mapWires (G3Lift.placeFun rData rAnc)` — the wire renaming (`G3Lift/Defs.lean`) along the
   placement function (`G3Lift/Defs.lean`):
       kmx wire `q < 25`        (bit `q` of `y`)        ↦ `rData ⟨25 + q, _⟩`
       kmx wire `25 ≤ q < 50`   (bit `q - 25` of `b`)   ↦ `rData ⟨q - 25, _⟩`
       kmx wire `50 ≤ q < 108`  (work wire `q - 50`)    ↦ `rAnc ⟨q - 50, _⟩`
   i.e. the official order of `arcsinProgram` (`Primitives/Arcsin.lean:105-107`): `rData` = the 25
   output wires `b` followed by the 25 input wires `y`.
3. `G2CPS.tree Arcsin.Var.v` — the store elimination (`G2CPS/Transfer.lean`): the store program
   becomes a program over the single classical variable of the official `Arcsin.Var`.

The renaming comes first and the tree last; with this order `G2CPS.realizesCleanSubroutine_tree` and `G2CPS.count_tree` apply
to the program as they are.

The type of `program` is the type of the official `arcsinProgram` at `p.k = 25` with the workspace
size written as the literal `58` (`2 * 25 = 50` data wires, `108 = 50 + 58`).

`G3Lift.mapWires` is `noncomputable` (it decides injectivity of the renamed gate wires classically),
so `program` is `noncomputable`. The placement function `G3Lift.placeFun` is computable.
-/
module

public import QuantumComputationSpecs.A5MSpec.Prelude
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.ZC
public import QuantumComputationSpecs.A5MSpec.M.G2CPS.Transfer
public import QuantumComputationSpecs.A5MSpec.M.G3Lift.Defs

@[expose] public section

set_option linter.style.longLine false

namespace A4Spec

open G5P1Spec (N translateG)
open G5P2Spec (body)
open QuantumComputation.Specs

/-- **The placed program**: the circuit body (`translateG body`, 108 wires), placed on `rData`
(`b` on positions 0–24, `y` on positions 25–49) and `rAnc` (58 work wires) by the `G3Lift.placeFun`, in the single-variable tree form of the `G2CPS.tree`. -/
noncomputable def program {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n) :
    DynamicCircuit Arcsin.Var n :=
  G2CPS.tree Arcsin.Var.v
    (G3Lift.mapWires (G3Lift.placeFun rData rAnc) (translateG (n := N) body))

end A4Spec
