/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_walkLoad1 : (translateG (n := N) G5P2Spec.Data.walkLoad1).count PrimitiveGate.T = 340 := by
  decide +kernel

theorem F_walkLoad1 : (translateG (n := N) G5P2Spec.Data.walkLoad1).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_walkLoad1
#print axioms G5P2Proof.F_walkLoad1
