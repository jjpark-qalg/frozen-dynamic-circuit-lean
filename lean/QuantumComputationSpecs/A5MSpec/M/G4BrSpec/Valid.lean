/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The code set written in the main theorem equals the library's valid inputs.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G4BrSpec.Reg

@[expose] public section

set_option linter.style.longLine false

/-! # Valid 25-bit codes

`arcsinValidInputs 25` (library, `Primitives/Arcsin.lean`) is `|twosCompInt y| ≤ 2^23`.  As 25-bit codes:
`Y = 0` is `y = 0`; `Y = 1..2^23` is `1 ≤ y ≤ 2^23`; `Y = -2^23..-1` is `2^25 - 2^23 ≤ y < 2^25`.
`2^23 + 1 + 2^23 = 16,777,217` codes. -/

namespace G4BrSpec

open QuantumComputation.Specs

/-- two's-complement value of a 25-bit code (same statement as the `LP2Spec.M40.Ev.twosCompInt_25`,
re-proved here so that this module does not import the analysis files) -/
theorem twosCompInt_25 (u : Fin (2 ^ 25)) :
    twosCompInt u = if u.val < 2 ^ 24 then (u.val : ℤ) else (u.val : ℤ) - 2 ^ 25 := by
  rw [twosCompInt, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofFin]
  split_ifs <;> omega

/-- the explicit code set of the main theorem is exactly the library's set of valid inputs -/
theorem mem_valid_iff (y : Fin (2 ^ 25)) :
    y ∈ arcsinValidInputs 25 ↔
      (y.val = 0 ∨ (1 ≤ y.val ∧ y.val ≤ 2 ^ 23) ∨ 2 ^ 25 - 2 ^ 23 ≤ y.val) := by
  have hy := y.isLt
  rw [arcsinValidInputs, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [twosCompInt_25, abs_le]
  norm_num only at hy ⊢
  split_ifs with h <;> constructor <;> intro _ <;> omega

end G4BrSpec
