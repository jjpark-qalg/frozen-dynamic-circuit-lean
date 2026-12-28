/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

`valid_run` follows from `full_run`.

`valid_run_of_full_run`: IF the pointwise run statement with the table `zC` holds for every `y`, `b`
(hypothesis = literally the statement of `Full.full_run`; NOT proved here), THEN the statement of
`Valid.valid_run` (table `zReg`, valid `y`) holds. Uses `A2BTProof.zCNat_eq_zReg_of_mem` only.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout
public import QuantumComputationSpecs.A5MSpec.M.A2BTProof.ZCTable

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P2Spec A2BTSpec
open G4BrSpec (zReg zRegFin)
open LP2Spec.M40 (z40Fin)
open QuantumComputation.Specs

/-- value of `zC` -/
theorem zC_val (y : Fin (2 ^ 25)) : (zC y).val = zCNat y.val % 2 ^ 25 := rfl

/-- value of `zRegFin` -/
theorem zRegFin_val (y : Fin (2 ^ 25)) : (zRegFin y).val = zReg y.val % 2 ^ 25 := rfl

/-- on a valid input the output offsets of the three tables agree mod `2^25` -/
theorem add_zC_eq_add_zReg (y : Fin (2 ^ 25)) (hy : y ∈ arcsinValidInputs 25) (b : ℕ) :
    (b + (zC y).val) % 2 ^ 25 = (b + zReg y.val) % 2 ^ 25 := by
  rw [zC_val, zCNat_eq_zReg_of_mem y hy, Nat.add_mod_mod]

theorem add_z40Fin_eq_add_zReg (y : Fin (2 ^ 25)) (hy : y ∈ arcsinValidInputs 25) (b : ℕ) :
    (b + (z40Fin y).val) % 2 ^ 25 = (b + zReg y.val) % 2 ^ 25 := by
  rw [← G4BrSpec.zRegFin_eq_z40Fin y hy, zRegFin_val, Nat.add_mod_mod]

/-- **`valid_run` from `full_run`** (the hypothesis is the statement of `Full.full_run`). -/
theorem valid_run_of_full_run
    (hfull : ∀ y b : Fin (2 ^ 25),
      validG body outZero (inp y.val b.val) = true ∧
        runG body (inp y.val b.val) = inp y.val ((b.val + (zC y).val) % 2 ^ 25))
    (y b : Fin (2 ^ 25)) (hy : y ∈ arcsinValidInputs 25) :
    validG body outZero (inp y.val b.val) = true ∧
      runG body (inp y.val b.val) = inp y.val ((b.val + zReg y.val) % 2 ^ 25) := by
  rw [← add_zC_eq_add_zReg y hy]
  exact hfull y b

end A2BTProof

#print axioms A2BTProof.valid_run_of_full_run
#print axioms A2BTProof.add_z40Fin_eq_add_zReg
