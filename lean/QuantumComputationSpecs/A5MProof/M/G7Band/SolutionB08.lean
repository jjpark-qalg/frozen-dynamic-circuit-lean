/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB08.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB08

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c56 : AccurateOn 8383489 8383744 := cell56

theorem band_c55 : AccurateOn 8383745 8384000 := cell55

theorem band_c54 : AccurateOn 8384001 8384256 := cell54

theorem band_c53 : AccurateOn 8384257 8384512 := cell53

theorem band_c52 : AccurateOn 8384513 8384768 := cell52

theorem band_c51 : AccurateOn 8384769 8385024 := cell51

theorem band_c50 : AccurateOn 8385025 8385280 := cell50

theorem band_c49 : AccurateOn 8385281 8385536 := cell49

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c56
#print axioms LP2Spec.M40.G7B.cell56
#print axioms LP2Spec.M40.G7B.c56_0
#print axioms LP2Spec.M40.G7B.band_c55
#print axioms LP2Spec.M40.G7B.cell55
#print axioms LP2Spec.M40.G7B.c55_0
#print axioms LP2Spec.M40.G7B.band_c54
#print axioms LP2Spec.M40.G7B.cell54
#print axioms LP2Spec.M40.G7B.c54_0
#print axioms LP2Spec.M40.G7B.band_c53
#print axioms LP2Spec.M40.G7B.cell53
#print axioms LP2Spec.M40.G7B.c53_0
#print axioms LP2Spec.M40.G7B.band_c52
#print axioms LP2Spec.M40.G7B.cell52
#print axioms LP2Spec.M40.G7B.c52_0
#print axioms LP2Spec.M40.G7B.band_c51
#print axioms LP2Spec.M40.G7B.cell51
#print axioms LP2Spec.M40.G7B.c51_0
#print axioms LP2Spec.M40.G7B.band_c50
#print axioms LP2Spec.M40.G7B.cell50
#print axioms LP2Spec.M40.G7B.c50_0
#print axioms LP2Spec.M40.G7B.band_c49
#print axioms LP2Spec.M40.G7B.cell49
#print axioms LP2Spec.M40.G7B.c49_0
