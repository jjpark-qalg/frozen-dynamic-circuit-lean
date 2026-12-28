/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_guardRestore_p1 : (translateG (n := N) G5P2Proof.guardRestore_p1).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_guardRestore_p1 : (translateG (n := N) G5P2Proof.guardRestore_p1).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_guardRestore_p2 : (translateG (n := N) G5P2Proof.guardRestore_p2).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_guardRestore_p2 : (translateG (n := N) G5P2Proof.guardRestore_p2).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_bUnconj : (translateG (n := N) G5P1Spec.Data.bUnconj).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_bUnconj : (translateG (n := N) G5P1Spec.Data.bUnconj).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_guardRestore_p1
#print axioms G5P2Proof.F_guardRestore_p1
#print axioms G5P2Proof.T_guardRestore_p2
#print axioms G5P2Proof.F_guardRestore_p2
#print axioms G5P2Proof.T_bUnconj
#print axioms G5P2Proof.F_bUnconj
