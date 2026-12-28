/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Prints the Lean circuit data back as kmx text, for the comparison with the circuit file.
Run through `scripts/check_circuit_data.sh`.  Not imported by any module.
-/
import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body

open G5P1Spec G5P2Spec

#eval show IO Unit from do
  for (nm, l) in bodySegs ++ [("pre", pre), ("sliceC", sliceC), ("post", post), ("body", body)] do
    IO.println s!"@@SEG {nm}"
    IO.print (kmxTextG l)
