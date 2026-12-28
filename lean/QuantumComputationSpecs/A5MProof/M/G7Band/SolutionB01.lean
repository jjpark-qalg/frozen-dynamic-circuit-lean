/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB01.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB01

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c80 : AccurateOn 8368129 8369152 := cell80

theorem band_c79 : AccurateOn 8369153 8370176 := cell79

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c80
#print axioms LP2Spec.M40.G7B.cell80
#print axioms LP2Spec.M40.G7B.c80_0
#print axioms LP2Spec.M40.G7B.band_c79
#print axioms LP2Spec.M40.G7B.cell79
#print axioms LP2Spec.M40.G7B.c79_0
