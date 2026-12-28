/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB07.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB07

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c61 : AccurateOn 8381441 8381952 := cell61

theorem band_c60 : AccurateOn 8381953 8382464 := cell60

theorem band_c59 : AccurateOn 8382465 8382976 := cell59

theorem band_c58 : AccurateOn 8382977 8383232 := cell58

theorem band_c57 : AccurateOn 8383233 8383488 := cell57

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c61
#print axioms LP2Spec.M40.G7B.cell61
#print axioms LP2Spec.M40.G7B.c61_0
#print axioms LP2Spec.M40.G7B.band_c60
#print axioms LP2Spec.M40.G7B.cell60
#print axioms LP2Spec.M40.G7B.c60_0
#print axioms LP2Spec.M40.G7B.band_c59
#print axioms LP2Spec.M40.G7B.cell59
#print axioms LP2Spec.M40.G7B.c59_0
#print axioms LP2Spec.M40.G7B.band_c58
#print axioms LP2Spec.M40.G7B.cell58
#print axioms LP2Spec.M40.G7B.c58_0
#print axioms LP2Spec.M40.G7B.band_c57
#print axioms LP2Spec.M40.G7B.cell57
#print axioms LP2Spec.M40.G7B.c57_0
