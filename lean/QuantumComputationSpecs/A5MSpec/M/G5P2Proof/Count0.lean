/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_bAddY : (translateG (n := N) G5P2Spec.Data.bAddY).count PrimitiveGate.T = 96 := by
  decide +kernel

theorem F_bAddY : (translateG (n := N) G5P2Spec.Data.bAddY).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_frontendUFwd : (translateG (n := N) G5P2Spec.Data.frontendUFwd).count PrimitiveGate.T = 92 := by
  decide +kernel

theorem F_frontendUFwd : (translateG (n := N) G5P2Spec.Data.frontendUFwd).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_gap0 : (translateG (n := N) G5P2Spec.Data.gap0).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_gap0 : (translateG (n := N) G5P2Spec.Data.gap0).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_walkLoad0 : (translateG (n := N) G5P2Spec.Data.walkLoad0).count PrimitiveGate.T = 372 := by
  decide +kernel

theorem F_walkLoad0 : (translateG (n := N) G5P2Spec.Data.walkLoad0).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_bAddY
#print axioms G5P2Proof.F_bAddY
#print axioms G5P2Proof.T_frontendUFwd
#print axioms G5P2Proof.F_frontendUFwd
#print axioms G5P2Proof.T_gap0
#print axioms G5P2Proof.F_gap0
#print axioms G5P2Proof.T_walkLoad0
#print axioms G5P2Proof.F_walkLoad0
