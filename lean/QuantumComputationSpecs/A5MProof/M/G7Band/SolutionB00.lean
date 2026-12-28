/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Near1.Cell75
public import QuantumComputationSpecs.A5MProof.M.G7Near1.Cell28
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

namespace LP2Spec.M40.G7B

theorem band_c75 : AccurateOn 8373249 8374272 := LP2Spec.M40.G7.cell75

theorem band_c28 : AccurateOn 8388097 8388160 := LP2Spec.M40.G7.cell28

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c75
#print axioms LP2Spec.M40.G7B.band_c28
