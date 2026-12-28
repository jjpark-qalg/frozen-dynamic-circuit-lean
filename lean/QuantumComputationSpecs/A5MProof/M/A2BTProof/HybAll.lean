/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Validity and the frame part of `full_run`, for all inputs.

`body_valid_frame`: for every 25-bit code `y` and every `b` (work wires 0) the run of the whole circuit body is valid (`validG body outZero = true`: every `R` is on a zero wire, every measurement
record is paid, including the 133 deferred ones), wires 0–24 are restored to `y` and the 58 work
wires end 0. Nothing is claimed about wires 25–49 (the `b` register).

Proof: the hybrid check `hpipe` (truth tables over the low 18 bits of `y`, atoms for `b`) is
evaluated by the kernel for each of the 128 values of the high 7 bits (`HybCases*.lean`), and
`hpipe_sound` (`HybInit.lean`). The two arithmetic facts used are the `q102_zero`, `q107_zero` of
the L-P1 proof of `b_add_C0` (`C0Bridge.lean`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybCasesAll

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec

/-- **the whole body is valid, restores `y` and the work wires, for every input** -/
theorem body_valid_frame (y b : ℕ) (hy : y < 2 ^ 25) :
    validG G5P2Spec.body outZero (inp y b) = true ∧
      ∀ w : Fin 108, (w.val < 25 ∨ 50 ≤ w.val) → runG G5P2Spec.body (inp y b) w = inp y b w :=
  hpipe_sound 18 (y / 2 ^ 18) 136 chunksPre chunksC0 chunksRest G5P2Spec.body body_chunks c0_chunks
    body_varBound (by omega) (all_cases _ (by omega)) y b rfl

end A2BTProof
