/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_jointWalk_p0 : (translateG (n := N) G5P2Proof.jointWalk_p0).count PrimitiveGate.T = 256 := by
  decide +kernel

theorem F_jointWalk_p0 : (translateG (n := N) G5P2Proof.jointWalk_p0).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_jointWalk_p1 : (translateG (n := N) G5P2Proof.jointWalk_p1).count PrimitiveGate.T = 40 := by
  decide +kernel

theorem F_jointWalk_p1 : (translateG (n := N) G5P2Proof.jointWalk_p1).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_jointWalk_p0
#print axioms G5P2Proof.F_jointWalk_p0
#print axioms G5P2Proof.T_jointWalk_p1
#print axioms G5P2Proof.F_jointWalk_p1
