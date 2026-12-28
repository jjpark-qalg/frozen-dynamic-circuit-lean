/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_hornerOuterFwd_p3 : (translateG (n := N) G5P2Proof.hornerOuterFwd_p3).count PrimitiveGate.T = 252 := by
  decide +kernel

theorem F_hornerOuterFwd_p3 : (translateG (n := N) G5P2Proof.hornerOuterFwd_p3).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_hornerOuterFwd_p4 : (translateG (n := N) G5P2Proof.hornerOuterFwd_p4).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_hornerOuterFwd_p4 : (translateG (n := N) G5P2Proof.hornerOuterFwd_p4).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_guardRestore_p0 : (translateG (n := N) G5P2Proof.guardRestore_p0).count PrimitiveGate.T = 80 := by
  decide +kernel

theorem F_guardRestore_p0 : (translateG (n := N) G5P2Proof.guardRestore_p0).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_hornerOuterFwd_p3
#print axioms G5P2Proof.F_hornerOuterFwd_p3
#print axioms G5P2Proof.T_hornerOuterFwd_p4
#print axioms G5P2Proof.F_hornerOuterFwd_p4
#print axioms G5P2Proof.T_guardRestore_p0
#print axioms G5P2Proof.F_guardRestore_p0
