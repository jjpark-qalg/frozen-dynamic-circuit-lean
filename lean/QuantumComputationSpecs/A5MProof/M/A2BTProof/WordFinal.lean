/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The readings R1–R6 for every code, and the statement of `body_b0` (from the 128 kernel
evaluations `WordCasesAll.wcases_all`, the soundness `WordSound.chkW_word` and the reduction
`EvalWord.body_b0_of_word`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.WordSound
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.WordCasesAll

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open Operator LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP1Proof.B1 (regV c0W)
open LP1EProof.D.Horner (loW hiW)
open LP2Spec.M40 (absY zWin)
open G4BrSpec (uLow wordOf wC0 wC0f wLo wHi wC2)

/-- **the six readings, for every code `y`** (the hypothesis of `body_b0_of_word`) -/
theorem word_readings (y : Fin (2 ^ 25)) :
    regV c0W (m2 y.val y.val) = wC0 (wordOf (absY y.val)) ∧
    zWire (m3b y.val y.val) = zWin (uLow (absY y.val)) (vOfC (absY y.val)) ∧
    regVal loW (m3b y.val y.val) = wLo (wordOf (absY y.val)) ∧
    regVal hiW (m3b y.val y.val) = wHi (wordOf (absY y.val)) ∧
    c2Wire (m3b y.val y.val) = wC2 (wordOf (absY y.val)) ∧
    2 * tl (m3b y.val y.val) = wC0f (wordOf (absY y.val)) :=
  chkW_word 18 (y.val / 2 ^ 18) 136 (by norm_num)
    (wcases_all _ (by have := y.isLt; omega)) y.val rfl y.isLt

/-- **the `b` register after the body, for the input `b = 0`, holds `zC y`** -/
theorem body_b0_closed (y : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25) :
    runG G5P2Spec.body (inp y.val 0) ⟨25 + i, by unfold N; omega⟩ = bz (zC y).val i :=
  body_b0_of_word word_readings y i hi

end A2BTProof
