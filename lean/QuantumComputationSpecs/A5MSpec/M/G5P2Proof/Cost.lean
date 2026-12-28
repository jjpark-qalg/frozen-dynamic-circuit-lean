/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The two main theorems are proved by additivity of the count over the 29 parts of `body`
(`G5P2Proof.count_flatten`, `G5P2Proof.body_eq_flat`) and one kernel `decide` per part
(`G5P2Proof/Count0..10.lean`, `CountAll.lean`).

The statements are about the translation of the bound literal constant `body` (kmx [52, 53708),
`Body.lean`), not about an abstract class of lists. Under the fixed L-P1 pairing every `CCX` of the
body is the second half of a pair `R t ; CCX a b t` (a clean AND, 4 T); there are 1,138 pairs and no
lone `CCX` (a lone `CCX` would be one `TOFF`): `T = 4 × 1138 = 4552`, `TOFF = 0`. The same
expressions are evaluated on the bound constant by the `#guard`s below.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.CountAdd
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.HeadSafe
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.CountAll
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.CountAdd
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.HeadSafe
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.CountAll

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5P2Spec.Cost

open LP1Spec G5P1Spec G5P2Spec

/-- **`Cost_` main theorem (T).**  `4 × 1138` clean ANDs. -/
theorem body_count_T : (translateG (n := N) body).count PrimitiveGate.T = 4552 := by
  rw [G5P2Proof.body_eq_flat, G5P2Proof.count_flatten _ _ G5P2Proof.hs_all]
  exact G5P2Proof.sum_T

/-- **`Cost_` main theorem (TOFF).** -/
theorem body_count_TOFF : (translateG (n := N) body).count PrimitiveGate.TOFF = 0 := by
  rw [G5P2Proof.body_eq_flat, G5P2Proof.count_flatten _ _ G5P2Proof.hs_all]
  exact G5P2Proof.sum_F

/-! ## Static facts about the bound constant (no `sorry`; `#guard` = evaluation) -/

set_option linter.hashCommand false

-- the same numbers as the cost theorems, evaluated on the bound constant
#guard (translateG (n := N) body).count PrimitiveGate.T = 4552
#guard (translateG (n := N) body).count PrimitiveGate.TOFF = 0
-- pairing statistics: 1,138 clean ANDs, no lone CCX, no lone R
#guard (gstats (n := N) body).andC = 1138
#guard (gstats (n := N) body).loneCCX = 0
#guard (gstats (n := N) body).loneR = 0
-- the program is the whole body
#guard kmxLineCount body = 53708 - 52
-- per data segment (sum 4552); no pair straddles a segment boundary
#guard (bodySegs.map fun p ↦ (translateG (n := N) p.2).count PrimitiveGate.T) =
  [96, 92, 0, 372, 340, 336, 320, 180, 212, 0, 280, 1296, 80, 0, 280, 212, 0, 0, 364, 92]
#guard (bodySegs.map fun p ↦ (translateG (n := N) p.2).count PrimitiveGate.TOFF) =
  List.replicate 20 0
#guard noPairChain (bodySegs.map (·.2))
#guard body = (bodySegs.map (·.2)).flatten

end G5P2Spec.Cost

#print axioms G5P2Spec.Cost.body_count_T
#print axioms G5P2Spec.Cost.body_count_TOFF
