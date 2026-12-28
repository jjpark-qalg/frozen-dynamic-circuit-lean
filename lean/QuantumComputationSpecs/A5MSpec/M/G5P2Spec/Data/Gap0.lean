/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Instruction data of the circuit segment `gap X q78 X q88 X q78 X q88`, kmx lines [433, 437)
(0-based, kmx with the register-declaration lines), 4 kmx lines = 4 extended instructions. Generated
by a script from `circuit.kmb` (SHA-256
2492e308829fde65fcadddbd2b2ae4130aaebf2aa4a720c24fd2f2cc0a3857d4) converted to kmx by kickmix.
SHA-256 of the kmx text of the segment:
5318187505753e46f612d3b069ae1b15d1f3ced1fc05fef0a784005b331a13d7. Do not edit by hand. Chunk
boundaries never separate an L-P1 pair (`R t ; CCX a b t`, `HMR q v ; CZ a c if v`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.GKmb

@[expose] public section

namespace G5P2Spec.Data

open LP1Spec G5P1Spec

/-- chunk 0 of `gap0` -/
def gap0_00 : List GInstr := [
  .base (.x 78), .base (.x 88), .base (.x 78), .base (.x 88)]

/-- The extended kmx instructions of `gap X q78 X q88 X q78 X q88` in circuit order. -/
def gap0 : List GInstr :=
  gap0_00

end G5P2Spec.Data
