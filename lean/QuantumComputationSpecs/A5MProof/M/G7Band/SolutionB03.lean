/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB03.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB03

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c76 : AccurateOn 8372225 8373248 := cell76

theorem band_c74 : AccurateOn 8374273 8375296 := cell74

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c76
#print axioms LP2Spec.M40.G7B.cell76
#print axioms LP2Spec.M40.G7B.c76_0
#print axioms LP2Spec.M40.G7B.band_c74
#print axioms LP2Spec.M40.G7B.cell74
#print axioms LP2Spec.M40.G7B.c74_0
