/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

PROOF module of `QuantumComputationSpecs/G4BrSpec/Bridge.lean` (statements copied unchanged). The bridge statement between the register-level arithmetic model `G4BrSpec.zReg` and the
integer model `LP2Spec.M40.z40`.

Proof (path B): `G4BrProof.zRegMag_eq` (`Arith.lean`, symbolic) from the kernel-checked `cellOK_all`
(`CellCheck.lean`, 342 cells) and `sdR_all` (`SdRange0..5.lean`, 89 `C2` values × 1024 `zi`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G4BrSpec.Valid
public import QuantumComputationSpecs.A5MSpec.M.G4BrProof.CellCheck

@[expose] public section

set_option linter.style.longLine false

namespace G4BrProof

open LP2Spec.M40 (zMag absY)
open G4BrSpec

/-- **magnitude-level bridge (ℤ, no modulus)**, unconditional: `zRegMag A = zMag A` for every `A ≤ 2^23` -/
theorem zRegMag_eq_zMag (A : ℕ) (hA : A ≤ 2 ^ 23) : zRegMag A = zMag A :=
  zRegMag_eq cellOK_all sdR_all A hA

end G4BrProof

namespace G4BrSpec

open LP2Spec.M40 (z40 z40Fin)
open QuantumComputation.Specs

/-- **[main] bridge on every valid input.**  For every 25-bit two's-complement code `y` that is a valid
input — `Y = 0` (`y = 0`), `Y = 1..2^23` (`1 ≤ y ≤ 2^23`), or `Y = -2^23..-1` (`2^25 - 2^23 ≤ y < 2^25`),
16,777,217 codes — the register-level model equals the integer model.  No other premise. -/
theorem zReg_eq_z40 :
    ∀ y : ℕ, y < 2 ^ 25 → (y = 0 ∨ (1 ≤ y ∧ y ≤ 2 ^ 23) ∨ 2 ^ 25 - 2 ^ 23 ≤ y) →
      zReg y = z40 y := by
  intro y hy hv
  have hA : LP2Spec.M40.absY y ≤ 2 ^ 23 := by
    unfold LP2Spec.M40.absY
    split_ifs <;> omega
  unfold zReg z40
  simp only [G4BrProof.zRegMag_eq_zMag _ hA]

/-- **[derived] the same on the library's valid inputs, as output tables** (`z40Fin` is the `z` used by the
L-P2 statements).  Follows from `zReg_eq_z40` and `mem_valid_iff`. -/
theorem zRegFin_eq_z40Fin :
    ∀ y : Fin (2 ^ 25), y ∈ arcsinValidInputs 25 → zRegFin y = z40Fin y := by
  intro y hy
  have h := zReg_eq_z40 y.val y.isLt ((mem_valid_iff y).mp hy)
  simp only [zRegFin, z40Fin, h]

end G4BrSpec
