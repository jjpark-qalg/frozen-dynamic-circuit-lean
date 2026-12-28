/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB05.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB05

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c69 : AccurateOn 8377345 8377856 := cell69

theorem band_c68 : AccurateOn 8377857 8378368 := cell68

theorem band_c67 : AccurateOn 8378369 8378880 := cell67

theorem band_c66 : AccurateOn 8378881 8379392 := cell66

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c69
#print axioms LP2Spec.M40.G7B.cell69
#print axioms LP2Spec.M40.G7B.c69_0
#print axioms LP2Spec.M40.G7B.band_c68
#print axioms LP2Spec.M40.G7B.cell68
#print axioms LP2Spec.M40.G7B.c68_0
#print axioms LP2Spec.M40.G7B.band_c67
#print axioms LP2Spec.M40.G7B.cell67
#print axioms LP2Spec.M40.G7B.c67_0
#print axioms LP2Spec.M40.G7B.band_c66
#print axioms LP2Spec.M40.G7B.cell66
#print axioms LP2Spec.M40.G7B.c66_0
