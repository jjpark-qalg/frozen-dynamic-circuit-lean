/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The contiguous circuit kmx slices the statements are about. Definitions only.

All segments are the generated literal data `G5P1Spec.Data.*` (kmx lines, 0-based, half-open):

| slice    | kmx lines        | segments (in order)                                                        |
|----------|------------------|----------------------------------------------------------------------------|
| `sliceA` | [30131, 53516)   | unlookup · joint_walk                                                      |
| `sliceB` | [22212, 53516)   | guard_restore · b_unconj · horner_inner_rev · barrel_rev · gap2 · sliceA   |
| `sliceC` | [10774, 53516)   | b_add_C0 · barrel_fwd · gap1 · horner_inner_fwd · horner_outer_fwd · sliceB |

`Check.lean` verifies (by `#guard`/`decide`) the kmx line counts, the statistics, and the agreement
of the segments with the L-P1 data (`LP1Spec.BAddC0.block`, `LP1ESpec.Barrel.block`,
`LP1ESpec.Horner.block`, `LP1FSpec.Outer.block`); `EmitKmx.lean` emits the kmx text for the
SHA-256 round trip.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BAddC0
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BarrelFwd
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.Gap1
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.HornerInnerFwd
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.HornerOuterFwd
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.GuardRestore
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BUnconj
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.HornerInnerRev
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BarrelRev
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.Gap2
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.Unlookup
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.JointWalk

@[expose] public section

namespace G5P1Spec

open Data

/-- Number of wires of the circuit (`q0`–`q107`). -/
abbrev N : ℕ := 108

/-- unlookup · joint_walk, kmx [30131, 53516). -/
def sliceA : List GInstr := unlookup ++ jointWalk

/-- guard_restore … joint_walk, kmx [22212, 53516). -/
def sliceB : List GInstr :=
  guardRestore ++ bUnconj ++ hornerInnerRev ++ barrelRev ++ gap2 ++ sliceA

/-- b_add_C0 … joint_walk, kmx [10774, 53516). -/
def sliceC : List GInstr :=
  bAddC0 ++ barrelFwd ++ gap1 ++ hornerInnerFwd ++ hornerOuterFwd ++ sliceB

end G5P1Spec
