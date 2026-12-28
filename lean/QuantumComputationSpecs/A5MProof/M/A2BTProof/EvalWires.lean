/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The statement `body_b0` reduced to four wire-level readings.

`body_b0_of_wires` (**conditional**): if for every code `y`, with `U = uLow |Y|`, `v = vOfC |Y|`, `w
= wordOf |Y|`, `z = zWin U v`,

* (a) the C0 word wires before `b_add_C0` hold `wC0 w`;
* (b) wires 1–16 before `horner_outer_fwd` hold `z` (`zWire`);
* (c) the 17 accumulator wires before `horner_outer_fwd` hold `acc1Reg w (z / 2^6)` (`aWire`);
* (d) the guard bits before `horner_outer_fwd` hold half of `wC0f w` (`2 · tl = wC0f w`),

then the statement of `body_b0` holds.

The arithmetic is done: `OuterId.addend_outerRows` (the outer addend is `(outerRows a z + 2^29) /
2`) and `evC_of_wires` below.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.B0Reduce
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.OuterId

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP1Proof.B1 (regV c0W)
open LP2Spec.M40 (absY zWin outerRows)
open G4BrSpec (evalReg uLow wordOf wC0 wC0f acc1Reg)

/-- **the circuit's table term from the four wire readings** -/
theorem evC_of_wires (y c U v w : ℕ)
    (h1 : regV c0W (m2 y c) = wC0 w)
    (h2 : zWire (m4 y c) = zWin U v)
    (h3 : aWire (m4 y c) = acc1Reg w (zWin U v / 2 ^ 6))
    (h4 : 2 * tl (m4 y c) = wC0f w) :
    ((evC y c : ℕ) : ZMod (2 ^ 25)) = ((evalReg U v w : ℤ) : ZMod (2 ^ 25)) := by
  have ha := (addend_outerRows (m4 y c)).2
  rw [h3, h2] at ha
  have he : evalReg U v w = Int.fdiv (((wC0 w * 2 ^ 4 + wC0f w : ℕ) : ℤ) +
      outerRows (acc1Reg w (zWin U v / 2 ^ 6)) (zWin U v)) 16 := rfl
  have key : ((evC y c : ℕ) : ℤ) = evalReg U v w + ((2 ^ 25 : ℕ) : ℤ) := by
    rw [he, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
    unfold evC
    rw [h1, ← h4]
    generalize outerRows (acc1Reg w (zWin U v / 2 ^ 6)) (zWin U v) = O at ha ⊢
    generalize LP1FProof.D.addend (m4 y c) = ad at ha ⊢
    generalize tl (m4 y c) = t
    generalize wC0 w = c0
    push_cast
    omega
  have h5 := congrArg (Int.cast : ℤ → ZMod (2 ^ 25)) key
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] at h5
  exact h5

/-- **[conditional] `body_b0` from the four wire readings.**  The hypothesis is not proved in this
file; `body_b0` itself is proved in `WordFinal.lean`. -/
theorem body_b0_of_wires
    (hW : ∀ y : Fin (2 ^ 25),
      regV c0W (m2 y.val y.val) = wC0 (wordOf (absY y.val)) ∧
      zWire (m4 y.val y.val) = zWin (uLow (absY y.val)) (vOfC (absY y.val)) ∧
      aWire (m4 y.val y.val) =
        acc1Reg (wordOf (absY y.val)) (zWin (uLow (absY y.val)) (vOfC (absY y.val)) / 2 ^ 6) ∧
      2 * tl (m4 y.val y.val) = wC0f (wordOf (absY y.val)))
    (y : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25) :
    runG G5P2Spec.body (inp y.val 0) ⟨25 + i, by unfold N; omega⟩ = bz (zC y).val i :=
  body_b0_of_eval (fun y ↦ evC_of_wires y.val y.val _ _ _ (hW y).1 (hW y).2.1 (hW y).2.2.1
    (hW y).2.2.2) y i hi

end A2BTProof
