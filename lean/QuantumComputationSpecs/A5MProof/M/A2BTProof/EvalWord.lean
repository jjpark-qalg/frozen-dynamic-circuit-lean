/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The statement `body_b0` reduced to readings of the table word and of the window.

`body_b0_of_word` (**conditional**): if for every code `y`, with `w = wordOf |Y|` and `z = zWin
(uLow |Y|) (vOfC |Y|)`,

* the C0 word wires before `b_add_C0` (state `m2`) hold `wC0 w`;
* after barrel_fwd · gap (state `m3b`): wires 1–16 hold `z`, the `lo` / `hi` registers hold `wLo w`
  / `wHi w`, the C2 wires hold `wC2 w`, and the guard bits hold half of `wC0f w`,

then the statement of `body_b0` holds. No arithmetic is left in the hypothesis: both Horner blocks
are discharged here (`InnerStage.inner_model`, `OuterId.addend_outerRows`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.EvalWires
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.InnerStage

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open Operator LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP1Proof.B1 (regV c0W)
open LP1EProof.D.Horner (loW hiW)
open LP2Spec.M40 (absY zWin)
open G4BrSpec (uLow wordOf wC0 wC0f wLo wHi wC2 acc1Reg)

/-- the state after barrel_fwd · gap (before `horner_inner_fwd`) -/
def m3b (y c : ℕ) : BitAssignment 108 :=
  brun (G5P1Spec.Data.barrelFwd ++ G5P1Spec.Data.gap1) (m3 y c)

theorem m4_eq (y c : ℕ) : m4 y c = brun G5P1Spec.Data.hornerInnerFwd (m3b y c) := by
  unfold m4 m3b S2
  rw [brun_append]

set_option maxRecDepth 1000000 in
/-- the 22 carries of `horner_inner_fwd` are in the tracked zero mask before the block -/
theorem zc3b : (LP1ESpec.Horner.ancQ.all fun q ↦
    ((G5P1Spec.Data.barrelFwd ++ G5P1Spec.Data.gap1).foldl zstep Z2).testBit (q % 108)) = true := by
  decide +kernel

theorem val3b (y c : ℕ) : LP1EProof.D.Horner.valid (m3b y c) := by
  intro q hq
  have h := zc3b
  rw [List.all_eq_true] at h
  exact zrun_sound _ Z2 _ (zi3 y c) (LP1EProof.D.wq q) (h q hq)

theorem wq_eq (k : ℕ) : LP1EProof.D.wq k = LP1ESpec.wq k := rfl

theorem z_off : ∀ q : Fin 17, 1 ≤ q.val →
    (∀ i, loW i ≠ LP1ESpec.wq q.val) ∧ (∀ i, hiW i ≠ LP1ESpec.wq q.val) := by decide

theorem t_off : (∀ i, loW i ≠ (⟨75, by omega⟩ : Fin 108)) ∧ (∀ i, hiW i ≠ (⟨75, by omega⟩ : Fin 108)) ∧
    (∀ i, loW i ≠ (⟨77, by omega⟩ : Fin 108)) ∧ (∀ i, hiW i ≠ (⟨77, by omega⟩ : Fin 108)) ∧
    (∀ i, loW i ≠ (⟨82, by omega⟩ : Fin 108)) ∧ (∀ i, hiW i ≠ (⟨82, by omega⟩ : Fin 108)) := by decide

theorem zWire_congr (β γ : BitAssignment 108)
    (h : ∀ q, 1 ≤ q → q ≤ 16 → γ (LP1ESpec.wq q) = β (LP1ESpec.wq q)) : zWire γ = zWire β := by
  unfold zWire
  rw [h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 3 (by omega) (by omega), h 4 (by omega) (by omega), h 5 (by omega) (by omega), h 6 (by omega) (by omega), h 7 (by omega) (by omega), h 8 (by omega) (by omega), h 9 (by omega) (by omega), h 10 (by omega) (by omega), h 11 (by omega) (by omega), h 12 (by omega) (by omega), h 13 (by omega) (by omega), h 14 (by omega) (by omega), h 15 (by omega) (by omega), h 16 (by omega) (by omega)]

/-- `zi` is the window without its low six bits -/
theorem ziWire_eq (β : BitAssignment 108) : ziWire β = zWire β / 2 ^ 6 := by
  unfold ziWire zWire
  simp only [wq_eq]
  have b1 := ZMod.val_lt (β (LP1ESpec.wq 1))
  have b2 := ZMod.val_lt (β (LP1ESpec.wq 2))
  have b3 := ZMod.val_lt (β (LP1ESpec.wq 3))
  have b4 := ZMod.val_lt (β (LP1ESpec.wq 4))
  have b5 := ZMod.val_lt (β (LP1ESpec.wq 5))
  have b6 := ZMod.val_lt (β (LP1ESpec.wq 6))
  have b7 := ZMod.val_lt (β (LP1ESpec.wq 7))
  have b8 := ZMod.val_lt (β (LP1ESpec.wq 8))
  have b9 := ZMod.val_lt (β (LP1ESpec.wq 9))
  have b10 := ZMod.val_lt (β (LP1ESpec.wq 10))
  have b11 := ZMod.val_lt (β (LP1ESpec.wq 11))
  have b12 := ZMod.val_lt (β (LP1ESpec.wq 12))
  have b13 := ZMod.val_lt (β (LP1ESpec.wq 13))
  have b14 := ZMod.val_lt (β (LP1ESpec.wq 14))
  have b15 := ZMod.val_lt (β (LP1ESpec.wq 15))
  have b16 := ZMod.val_lt (β (LP1ESpec.wq 16))
  omega

/-- the window and the guard bits are not touched by `horner_inner_fwd` -/
theorem m4_frame (y c : ℕ) : zWire (m4 y c) = zWire (m3b y c) ∧ tl (m4 y c) = tl (m3b y c) := by
  rw [m4_eq, inner_run _ (val3b y c)]
  obtain ⟨-, -, g3⟩ := inner_g (m3b y c)
  refine ⟨zWire_congr _ _ fun q h1 h2 ↦
    g3 (LP1ESpec.wq q) (z_off ⟨q, by omega⟩ h1).1 (z_off ⟨q, by omega⟩ h1).2, ?_⟩
  unfold tl
  rw [g3 _ t_off.1 t_off.2.1, g3 _ t_off.2.2.1 t_off.2.2.2.1, g3 _ t_off.2.2.2.2.1 t_off.2.2.2.2.2]

/-- **[conditional] `body_b0` from readings of the table word and of the window.**  The hypothesis
is proved in `WordFinal.lean`. -/
theorem body_b0_of_word
    (hW : ∀ y : Fin (2 ^ 25),
      regV c0W (m2 y.val y.val) = wC0 (wordOf (absY y.val)) ∧
      zWire (m3b y.val y.val) = zWin (uLow (absY y.val)) (vOfC (absY y.val)) ∧
      regVal loW (m3b y.val y.val) = wLo (wordOf (absY y.val)) ∧
      regVal hiW (m3b y.val y.val) = wHi (wordOf (absY y.val)) ∧
      c2Wire (m3b y.val y.val) = wC2 (wordOf (absY y.val)) ∧
      2 * tl (m3b y.val y.val) = wC0f (wordOf (absY y.val)))
    (y : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25) :
    runG G5P2Spec.body (inp y.val 0) ⟨25 + i, by unfold N; omega⟩ = bz (zC y).val i :=
  body_b0_of_wires (fun y ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW y
    obtain ⟨f1, f2⟩ := m4_frame y.val y.val
    refine ⟨h1, by rw [f1, h2], ?_, by rw [f2, h6]⟩
    rw [m4_eq]
    exact inner_model _ (val3b _ _) _ _ h3 h4 h5 (by rw [ziWire_eq, h2])) y i hi

end A2BTProof
