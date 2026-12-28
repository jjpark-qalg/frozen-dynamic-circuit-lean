/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Parts

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P2Spec

theorem T_hornerInnerRev : (translateG (n := N) G5P1Spec.Data.hornerInnerRev).count PrimitiveGate.T = 280 := by
  decide +kernel

theorem F_hornerInnerRev : (translateG (n := N) G5P1Spec.Data.hornerInnerRev).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_barrelRev : (translateG (n := N) G5P1Spec.Data.barrelRev).count PrimitiveGate.T = 212 := by
  decide +kernel

theorem F_barrelRev : (translateG (n := N) G5P1Spec.Data.barrelRev).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_gap2 : (translateG (n := N) G5P1Spec.Data.gap2).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_gap2 : (translateG (n := N) G5P1Spec.Data.gap2).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

theorem T_unlookup : (translateG (n := N) G5P1Spec.Data.unlookup).count PrimitiveGate.T = 0 := by
  decide +kernel

theorem F_unlookup : (translateG (n := N) G5P1Spec.Data.unlookup).count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end G5P2Proof

#print axioms G5P2Proof.T_hornerInnerRev
#print axioms G5P2Proof.F_hornerInnerRev
#print axioms G5P2Proof.T_barrelRev
#print axioms G5P2Proof.F_barrelRev
#print axioms G5P2Proof.T_gap2
#print axioms G5P2Proof.F_gap2
#print axioms G5P2Proof.T_unlookup
#print axioms G5P2Proof.F_unlookup
