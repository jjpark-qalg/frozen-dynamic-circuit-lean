/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB04.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB04

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c73 : AccurateOn 8375297 8375808 := cell73

theorem band_c72 : AccurateOn 8375809 8376320 := cell72

theorem band_c71 : AccurateOn 8376321 8376832 := cell71

theorem band_c70 : AccurateOn 8376833 8377344 := cell70

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c73
#print axioms LP2Spec.M40.G7B.cell73
#print axioms LP2Spec.M40.G7B.c73_0
#print axioms LP2Spec.M40.G7B.band_c72
#print axioms LP2Spec.M40.G7B.cell72
#print axioms LP2Spec.M40.G7B.c72_0
#print axioms LP2Spec.M40.G7B.band_c71
#print axioms LP2Spec.M40.G7B.cell71
#print axioms LP2Spec.M40.G7B.c71_0
#print axioms LP2Spec.M40.G7B.band_c70
#print axioms LP2Spec.M40.G7B.cell70
#print axioms LP2Spec.M40.G7B.c70_0
