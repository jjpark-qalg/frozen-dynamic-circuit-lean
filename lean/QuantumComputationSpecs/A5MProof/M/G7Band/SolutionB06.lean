/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB06.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB06

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c65 : AccurateOn 8379393 8379904 := cell65

theorem band_c64 : AccurateOn 8379905 8380416 := cell64

theorem band_c63 : AccurateOn 8380417 8380928 := cell63

theorem band_c62 : AccurateOn 8380929 8381440 := cell62

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c65
#print axioms LP2Spec.M40.G7B.cell65
#print axioms LP2Spec.M40.G7B.c65_0
#print axioms LP2Spec.M40.G7B.band_c64
#print axioms LP2Spec.M40.G7B.cell64
#print axioms LP2Spec.M40.G7B.c64_0
#print axioms LP2Spec.M40.G7B.band_c63
#print axioms LP2Spec.M40.G7B.cell63
#print axioms LP2Spec.M40.G7B.c63_0
#print axioms LP2Spec.M40.G7B.band_c62
#print axioms LP2Spec.M40.G7B.cell62
#print axioms LP2Spec.M40.G7B.c62_0
