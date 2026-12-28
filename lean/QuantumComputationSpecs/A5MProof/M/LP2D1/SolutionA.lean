/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of the main theorem of StatementA (Y = 0).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2D1.Common

@[expose] public section

namespace LP2Spec.M40.D1

theorem y0 : AccurateOn 0 0 := accurate_zero

end LP2Spec.M40.D1

#print axioms LP2Spec.M40.D1.y0
