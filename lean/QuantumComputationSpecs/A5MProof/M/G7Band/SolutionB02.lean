/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB02.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB02

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c78 : AccurateOn 8370177 8371200 := cell78

theorem band_c77 : AccurateOn 8371201 8372224 := cell77

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c78
#print axioms LP2Spec.M40.G7B.cell78
#print axioms LP2Spec.M40.G7B.c78_0
#print axioms LP2Spec.M40.G7B.band_c77
#print axioms LP2Spec.M40.G7B.cell77
#print axioms LP2Spec.M40.G7B.c77_0
