/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_jointWalk_p2 : (translateG (n := N) G5P2Proof.jointWalk_p2).count PrimitiveGate.T = 32 := by
  decide +kernel

theorem F_jointWalk_p2 : (translateG (n := N) G5P2Proof.jointWalk_p2).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_jointWalk_p3 : (translateG (n := N) G5P2Proof.jointWalk_p3).count PrimitiveGate.T = 36 := by
  decide +kernel

theorem F_jointWalk_p3 : (translateG (n := N) G5P2Proof.jointWalk_p3).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_frontendURev : (translateG (n := N) G5P2Spec.Data.frontendURev).count PrimitiveGate.T = 92 := by
  decide +kernel

theorem F_frontendURev : (translateG (n := N) G5P2Spec.Data.frontendURev).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_jointWalk_p2
#print axioms G5P2Proof.F_jointWalk_p2
#print axioms G5P2Proof.T_jointWalk_p3
#print axioms G5P2Proof.F_jointWalk_p3
#print axioms G5P2Proof.T_frontendURev
#print axioms G5P2Proof.F_frontendURev
