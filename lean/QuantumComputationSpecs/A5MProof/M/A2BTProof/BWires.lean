/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

`full_run` reduced to the value of the `b` register for the input `b = 0`.

`HybAll.body_valid_frame` proves, for all inputs, the validity half of `full_run` and its output on
every wire except 25–49. `Additive.body_additive` proves that the body adds to `b`: `b_out(y, b) =
(b + b_out(y, 0)) mod 2^25`. What is left is the table itself:

* `body_b0` — for every code `y`, with `b = 0` at the input, wire `25 + i` (`i < 25`) of the output
  of the body is bit `i` of `zC y`. A statement about 2^25 inputs; proved.
* `body_b_wires` — proved from `body_additive` and `body_b0`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybAll
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Additive
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.ZC
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.WordFinal

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec

/-- **the `b` register after the body, for the input `b = 0`, holds `zC y`**
(part ② of the split; 2^25 inputs).  See the header. -/
theorem body_b0 (y : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25) :
    runG G5P2Spec.body (inp y.val 0) ⟨25 + i, by unfold N; omega⟩ = bz (zC y).val i :=
  body_b0_closed y i hi

/-- **the `b` register after the body holds `b + zC y`**: from `body_additive` (part ①, proved,
`Additive.lean`) and `body_b0` (part ②, proved, `WordFinal.lean`). -/
theorem body_b_wires (y b : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25) :
    runG G5P2Spec.body (inp y.val b.val) ⟨25 + i, by unfold N; omega⟩ =
      bz ((b.val + (zC y).val) % 2 ^ 25) i := by
  have h0 : bv (runG G5P2Spec.body (inp y.val 0)) = (zC y).val :=
    bv_of_bits _ _ (zC y).isLt fun j ↦ body_b0 y j j.isLt
  have ha := body_additive y.val b.val
  rw [h0] at ha
  have hbit := bv_bit (runG G5P2Spec.body (inp y.val b.val)) ⟨i, hi⟩
  rw [ha] at hbit
  exact hbit

/-- **`full_run`'s statement follows from `body_b_wires`'s statement** (and the proved
`body_valid_frame`). -/
theorem full_run_of_bwires
    (hb : ∀ (y b : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25),
      runG G5P2Spec.body (inp y.val b.val) ⟨25 + i, by unfold N; omega⟩ =
        bz ((b.val + (zC y).val) % 2 ^ 25) i)
    (y b : Fin (2 ^ 25)) :
    validG G5P2Spec.body outZero (inp y.val b.val) = true ∧
      runG G5P2Spec.body (inp y.val b.val) = inp y.val ((b.val + (zC y).val) % 2 ^ 25) := by
  obtain ⟨hv, hf⟩ := body_valid_frame y.val b.val y.isLt
  refine ⟨hv, ?_⟩
  funext w
  obtain ⟨w, hw⟩ := w
  by_cases h1 : w < 25
  · rw [hf ⟨w, hw⟩ (Or.inl h1), inp_lo _ _ h1, inp_lo _ _ h1]
  · by_cases h2 : w < 50
    · obtain ⟨i, rfl⟩ : ∃ i, w = 25 + i := ⟨w - 25, by omega⟩
      rw [hb y b i (by omega), inp_mid _ _ (by omega)]
    · rw [hf ⟨w, hw⟩ (Or.inr (show 50 ≤ w by omega)), inp_hi _ _ (by omega), inp_hi _ _ (by omega)]

end A2BTProof
