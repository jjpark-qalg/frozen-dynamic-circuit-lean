/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proofs of `StatementB09.lean`
(same names, same statements).
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.CellsB09

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_c48 : AccurateOn 8385537 8385792 := cell48

theorem band_c47 : AccurateOn 8385793 8386048 := cell47

theorem band_c46 : AccurateOn 8386049 8386304 := cell46

theorem band_c45 : AccurateOn 8386305 8386432 := cell45

theorem band_c44 : AccurateOn 8386433 8386560 := cell44

theorem band_c43 : AccurateOn 8386561 8386688 := cell43

theorem band_c42 : AccurateOn 8386689 8386816 := cell42

theorem band_c41 : AccurateOn 8386817 8386944 := cell41

theorem band_c40 : AccurateOn 8386945 8387072 := cell40

theorem band_c39 : AccurateOn 8387073 8387200 := cell39

theorem band_c38 : AccurateOn 8387201 8387328 := cell38

theorem band_c37 : AccurateOn 8387329 8387456 := cell37

theorem band_c36 : AccurateOn 8387457 8387584 := cell36

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_c48
#print axioms LP2Spec.M40.G7B.cell48
#print axioms LP2Spec.M40.G7B.c48_0
#print axioms LP2Spec.M40.G7B.band_c47
#print axioms LP2Spec.M40.G7B.cell47
#print axioms LP2Spec.M40.G7B.c47_0
#print axioms LP2Spec.M40.G7B.band_c46
#print axioms LP2Spec.M40.G7B.cell46
#print axioms LP2Spec.M40.G7B.c46_0
#print axioms LP2Spec.M40.G7B.band_c45
#print axioms LP2Spec.M40.G7B.cell45
#print axioms LP2Spec.M40.G7B.c45_0
#print axioms LP2Spec.M40.G7B.band_c44
#print axioms LP2Spec.M40.G7B.cell44
#print axioms LP2Spec.M40.G7B.c44_0
#print axioms LP2Spec.M40.G7B.band_c43
#print axioms LP2Spec.M40.G7B.cell43
#print axioms LP2Spec.M40.G7B.c43_0
#print axioms LP2Spec.M40.G7B.band_c42
#print axioms LP2Spec.M40.G7B.cell42
#print axioms LP2Spec.M40.G7B.c42_0
#print axioms LP2Spec.M40.G7B.band_c41
#print axioms LP2Spec.M40.G7B.cell41
#print axioms LP2Spec.M40.G7B.c41_0
#print axioms LP2Spec.M40.G7B.band_c40
#print axioms LP2Spec.M40.G7B.cell40
#print axioms LP2Spec.M40.G7B.c40_0
#print axioms LP2Spec.M40.G7B.band_c39
#print axioms LP2Spec.M40.G7B.cell39
#print axioms LP2Spec.M40.G7B.c39_0
#print axioms LP2Spec.M40.G7B.band_c38
#print axioms LP2Spec.M40.G7B.cell38
#print axioms LP2Spec.M40.G7B.c38_0
#print axioms LP2Spec.M40.G7B.band_c37
#print axioms LP2Spec.M40.G7B.cell37
#print axioms LP2Spec.M40.G7B.c37_0
#print axioms LP2Spec.M40.G7B.band_c36
#print axioms LP2Spec.M40.G7B.cell36
#print axioms LP2Spec.M40.G7B.c36_0
