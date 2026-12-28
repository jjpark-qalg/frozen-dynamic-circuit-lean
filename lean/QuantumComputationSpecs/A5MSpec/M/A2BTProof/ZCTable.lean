/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

On magnitudes `A ≤ 2^23` the table `zC` of `A2BTSpec/ZC.lean` is the register-level model
`G4BrSpec.zReg`.

Symbolic: for `A ≤ 2^23` the flag is set only for `A = 0`, where `uLow 0 = 0` and `parU 0 = 0`, so
the barrel control `vOfC A` equals the `vOf A`. No enumeration of cells or rows.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.ZC
public import QuantumComputationSpecs.A5MSpec.M.G4BrProof.Bridge

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP2Spec.M40 (absY z40 z40Fin toFin)
open G4BrSpec (flag uLow uReg vOf zReg zRegMag zRegFin)
open A2BTSpec
open QuantumComputation.Specs

/-- for `A ≤ 2^23` the flag is set only at `A = 0` -/
theorem flag_eq_one_imp (A : ℕ) (hA : A ≤ 2 ^ 23) (hf : flag A = 1) : A = 0 := by
  unfold flag uReg at hf
  norm_num only at hA hf
  omega

/-- the barrel control of the integer model equals the one on `A ≤ 2^23` -/
theorem vOfC_eq_vOf (A : ℕ) (hA : A ≤ 2 ^ 23) : vOfC A = vOf A := by
  unfold vOfC vOf
  by_cases hf : flag A = 1
  · rw [if_pos hf, if_pos hf]
    obtain rfl := flag_eq_one_imp A hA hf
    decide
  · rw [if_neg hf, if_neg hf]

/-- magnitude level: `zCMag = zRegMag` on `A ≤ 2^23` -/
theorem zCMag_eq_zRegMag (A : ℕ) (hA : A ≤ 2 ^ 23) : zCMag A = zRegMag A := by
  unfold zCMag zRegMag
  rw [vOfC_eq_vOf A hA]

/-- `|Y| ≤ 2^23` for the valid codes -/
theorem absY_le_of_valid (y : ℕ) (hy : y < 2 ^ 25)
    (hv : y = 0 ∨ (1 ≤ y ∧ y ≤ 2 ^ 23) ∨ 2 ^ 25 - 2 ^ 23 ≤ y) : absY y ≤ 2 ^ 23 := by
  unfold absY
  split_ifs <;> omega

/-- code level: `zCNat = zReg` on the valid codes -/
theorem zCNat_eq_zReg (y : ℕ) (hy : y < 2 ^ 25)
    (hv : y = 0 ∨ (1 ≤ y ∧ y ≤ 2 ^ 23) ∨ 2 ^ 25 - 2 ^ 23 ≤ y) : zCNat y = zReg y := by
  unfold zCNat zReg
  simp only [zCMag_eq_zRegMag _ (absY_le_of_valid y hy hv)]

/-- on the library's valid inputs: `zCNat = zReg` -/
theorem zCNat_eq_zReg_of_mem (y : Fin (2 ^ 25)) (hy : y ∈ arcsinValidInputs 25) :
    zCNat y.val = zReg y.val :=
  zCNat_eq_zReg y.val y.isLt ((G4BrSpec.mem_valid_iff y).mp hy)

/-- on the library's valid inputs: `zC = zRegFin` -/
theorem zC_eq_zRegFin (y : Fin (2 ^ 25)) (hy : y ∈ arcsinValidInputs 25) : zC y = zRegFin y := by
  simp only [zC, zRegFin, zCNat_eq_zReg_of_mem y hy]

/-- on the library's valid inputs: `zC = z40Fin` (the statement of `Full.zC_eq_z40Fin_on_valid`) -/
theorem zC_eq_z40Fin (y : Fin (2 ^ 25)) (hy : y ∈ arcsinValidInputs 25) : zC y = z40Fin y :=
  (zC_eq_zRegFin y hy).trans (G4BrSpec.zRegFin_eq_z40Fin y hy)

end A2BTProof

#print axioms A2BTProof.zC_eq_z40Fin
#print axioms A2BTProof.zCNat_eq_zReg_of_mem
