/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_walkLoad3 : (translateG (n := N) G5P2Spec.Data.walkLoad3).count PrimitiveGate.T = 320 := by
  decide +kernel

theorem F_walkLoad3 : (translateG (n := N) G5P2Spec.Data.walkLoad3).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_bAddC0 : (translateG (n := N) G5P1Spec.Data.bAddC0).count PrimitiveGate.T = 180 := by
  decide +kernel

theorem F_bAddC0 : (translateG (n := N) G5P1Spec.Data.bAddC0).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_barrelFwd : (translateG (n := N) G5P1Spec.Data.barrelFwd).count PrimitiveGate.T = 212 := by
  decide +kernel

theorem F_barrelFwd : (translateG (n := N) G5P1Spec.Data.barrelFwd).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_gap1 : (translateG (n := N) G5P1Spec.Data.gap1).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_gap1 : (translateG (n := N) G5P1Spec.Data.gap1).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_walkLoad3
#print axioms G5P2Proof.F_walkLoad3
#print axioms G5P2Proof.T_bAddC0
#print axioms G5P2Proof.F_bAddC0
#print axioms G5P2Proof.T_barrelFwd
#print axioms G5P2Proof.F_barrelFwd
#print axioms G5P2Proof.T_gap1
#print axioms G5P2Proof.F_gap1
