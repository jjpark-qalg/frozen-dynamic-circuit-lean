/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

R1, the syntactic transport. For an injective wire map `w : Fin m → Fin n` and a well-formed
extended instruction list `l`,
    `mapWires w (translateG (n := m) l) = translateG (n := n) (l.map (renG w))`
(the wire renaming of the translated program is the translation of the renamed list; the greedy
pairings `R t ; CCX a b t` and `HMR q v ; CZ a c if v` fire at the same places). General lemmas: no
instruction list of the circuit is imported or unfolded, nothing depends on `n`, `m` or a placement.
Uses the piece lemmas of `G3Lift/LiftCount.lean` (`mapGate_inj`, `reg_singleton`, `reg_pair`,
`mapWiresC_single`, `mapWiresC_CNOT`, `mapWiresC_inverse_single`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A4Proof.Ren

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace A4Proof

open LP1Spec LP1Proof G5P1Spec G5P1Proof G3Lift

variable {m n : ℕ}

theorem wire_ren (w : Fin m → Fin n) {q : ℕ} (h : q < m) :
    wire? (n := n) (renQ w q) = some (w ⟨q, h⟩) := by
  simp [wire?, renQ, h]

theorem wire_m {q : ℕ} (h : q < m) : wire? (n := m) q = some ⟨q, h⟩ := by
  simp [wire?, h]

theorem reg_triple {w : Fin m → Fin n} (hw : Function.Injective w) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (⟨(QRegister.triple a b c hab hac hbc).wires.trans ⟨w, hw⟩⟩ : QRegister 3 n) =
      QRegister.triple (w a) (w b) (w c) (hw.ne hab) (hw.ne hac) (hw.ne hbc) := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  fin_cases i <;> rfl

theorem fin_ne {a b : ℕ} (ha : a < m) (hb : b < m) (h : a ≠ b) : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

/-! ## One instruction -/

section One
variable {w : Fin m → Fin n} (hw : Function.Injective w)
include hw

theorem tr_ccx (a b t : ℕ) (ha : a < m) (hb : b < m) (ht : t < m) (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) :
    mapWires w (LP1Spec.translate1 (n := m) (.ccx a b t)) =
      LP1Spec.translate1 (n := n) (.ccx (renQ w a) (renQ w b) (renQ w t)) := by
  have h : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ ∧ (⟨a, ha⟩ : Fin m) ≠ ⟨t, ht⟩ ∧ (⟨b, hb⟩ : Fin m) ≠ ⟨t, ht⟩ :=
    ⟨fin_ne ha hb hab, fin_ne ha ht hat, fin_ne hb ht hbt⟩
  have h' : w ⟨a, ha⟩ ≠ w ⟨b, hb⟩ ∧ w ⟨a, ha⟩ ≠ w ⟨t, ht⟩ ∧ w ⟨b, hb⟩ ≠ w ⟨t, ht⟩ :=
    ⟨hw.ne h.1, hw.ne h.2.1, hw.ne h.2.2⟩
  simp only [LP1Spec.translate1, wire_ren w ha, wire_ren w hb, wire_ren w ht, wire_m ha, wire_m hb,
    wire_m ht, dif_pos h, dif_pos h', mapWires, Circuit.TOFF, mapWiresC, mapGate_inj hw,
    reg_triple hw]

theorem tr_cx (c t : ℕ) (hc : c < m) (ht : t < m) (hct : c ≠ t) :
    mapWires w (LP1Spec.translate1 (n := m) (.cx c t)) =
      LP1Spec.translate1 (n := n) (.cx (renQ w c) (renQ w t)) := by
  have h1 : (⟨c, hc⟩ : Fin m) ≠ ⟨t, ht⟩ := fin_ne hc ht hct
  have h2 : w ⟨c, hc⟩ ≠ w ⟨t, ht⟩ := hw.ne h1
  simp only [LP1Spec.translate1, wire_ren w hc, wire_ren w ht, wire_m hc, wire_m ht, dif_pos h1,
    dif_pos h2, mapWires, mapWiresC_CNOT hw]

theorem tr_x (q : ℕ) (hq : q < m) :
    mapWires w (LP1Spec.translate1 (n := m) (.x q)) =
      LP1Spec.translate1 (n := n) (.x (renQ w q)) := by
  simp only [LP1Spec.translate1, wire_ren w hq, wire_m hq, mapWires, Circuit.X,
    mapWiresC_single hw]

theorem tr_z (q : ℕ) (hq : q < m) :
    mapWires w (LP1Spec.translate1 (n := m) (.z q)) =
      LP1Spec.translate1 (n := n) (.z (renQ w q)) := by
  simp only [LP1Spec.translate1, wire_ren w hq, wire_m hq, mapWires, Circuit.Z,
    mapWiresC_single hw]

theorem tr_czCirc (a c : Fin m) (h : a ≠ c) :
    mapWiresC w (czCirc a c h) = czCirc (w a) (w c) (hw.ne h) := by
  simp only [czCirc, mapWiresC, Circuit.single, Circuit.H, Circuit.CNOT, mapGate_inj hw,
    reg_singleton hw, reg_pair hw _ _ h (hw.ne h)]

theorem tr_cz (a c : ℕ) (ha : a < m) (hc : c < m) (hac : a ≠ c) :
    mapWires w (LP1Spec.translate1 (n := m) (.cz a c)) =
      LP1Spec.translate1 (n := n) (.cz (renQ w a) (renQ w c)) := by
  have h1 : (⟨a, ha⟩ : Fin m) ≠ ⟨c, hc⟩ := fin_ne ha hc hac
  have h2 : w ⟨a, ha⟩ ≠ w ⟨c, hc⟩ := hw.ne h1
  simp only [LP1Spec.translate1, wire_ren w ha, wire_ren w hc, wire_m ha, wire_m hc, dif_pos h1,
    dif_pos h2, mapWires, tr_czCirc hw]

theorem tr_hmr (q v : ℕ) (hq : q < m) :
    mapWires w (LP1Spec.translate1 (n := m) (.hmr q v)) =
      LP1Spec.translate1 (n := n) (.hmr (renQ w q) v) := by
  simp only [LP1Spec.translate1, wire_ren w hq, wire_m hq, hmrDeferred, mapWires, mapWiresC,
    DynamicCircuit.identity]
  simp only [Circuit.single, Circuit.H, Circuit.X, mapGate_inj hw, reg_singleton hw,
    QRegister.singleton_wires_apply]

theorem tr_czIf (a c v : ℕ) (ha : a < m) (hc : c < m) (hac : a ≠ c) :
    mapWires w (LP1Spec.translate1 (n := m) (.czIf a c v)) =
      LP1Spec.translate1 (n := n) (.czIf (renQ w a) (renQ w c) v) := by
  have h1 : (⟨a, ha⟩ : Fin m) ≠ ⟨c, hc⟩ := fin_ne ha hc hac
  have h2 : w ⟨a, ha⟩ ≠ w ⟨c, hc⟩ := hw.ne h1
  simp only [LP1Spec.translate1, wire_ren w ha, wire_ren w hc, wire_m ha, wire_m hc, dif_pos h1,
    dif_pos h2, mapWires, tr_czCirc hw, mapWiresC, DynamicCircuit.identity]

theorem tr_condZ (q v : ℕ) (hq : q < m) :
    mapWires w (GInstr.translate1 (n := m) (.condZ q v)) =
      GInstr.translate1 (n := n) (.condZ (renQ w q) v) := by
  simp only [GInstr.translate1, wire_ren w hq, wire_m hq, mapWires, Circuit.Z,
    DynamicCircuit.identity, mapWiresC, Circuit.single, mapGate_inj hw, reg_singleton hw]

theorem tr_condCZ (a c v : ℕ) (ha : a < m) (hc : c < m) (hac : a ≠ c) :
    mapWires w (GInstr.translate1 (n := m) (.condCZ a c v)) =
      GInstr.translate1 (n := n) (.condCZ (renQ w a) (renQ w c) v) := by
  have h1 : (⟨a, ha⟩ : Fin m) ≠ ⟨c, hc⟩ := fin_ne ha hc hac
  have h2 : w ⟨a, ha⟩ ≠ w ⟨c, hc⟩ := hw.ne h1
  simp only [GInstr.translate1, wire_ren w ha, wire_ren w hc, wire_m ha, wire_m hc, dif_pos h1,
    dif_pos h2, mapWires, tr_czCirc hw, mapWiresC, DynamicCircuit.identity]

/-- **R1 for one instruction.** -/
theorem translate1_ren (i : GInstr) (hi : i.wellFormed m = true) :
    mapWires w (GInstr.translate1 (n := m) i) = GInstr.translate1 (n := n) (renG w i) := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v⟩ | ⟨a, c, v⟩) | ⟨q, v⟩ | ⟨a, c, v⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi <;>
    simp only [renG, renK, GInstr.translate1]
  · simp only [LP1Spec.translate1, mapWires, mapWiresC, DynamicCircuit.identity]
  · exact tr_ccx hw a b t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact tr_cx hw c t (by omega) (by omega) (by omega)
  · exact tr_x hw q hi
  · exact tr_z hw q hi
  · exact tr_cz hw a c (by omega) (by omega) (by omega)
  · exact tr_hmr hw q v hi
  · exact tr_czIf hw a c v (by omega) (by omega) (by omega)
  · exact tr_condZ hw q v hi
  · exact tr_condCZ hw a c v (by omega) (by omega) (by omega)

/-! ## The two pairings -/

theorem andComputeOf_ren (t a b t₂ : ℕ) (ht : t < m) (ha : a < m) (hb : b < m) (ht₂ : t₂ < m) :
    (andComputeOf? (n := m) t a b t₂).map (mapWires w) =
      andComputeOf? (n := n) (renQ w t) (renQ w a) (renQ w b) (renQ w t₂) := by
  unfold andComputeOf?
  by_cases htt : t = t₂
  · subst htt
    simp only [if_true, wire_ren w ha, wire_ren w hb, wire_ren w ht, wire_m ha, wire_m hb,
      wire_m ht]
    by_cases h : (⟨a, ha⟩ : Fin m) ≠ ⟨t, ht⟩ ∧ (⟨b, hb⟩ : Fin m) ≠ ⟨t, ht⟩ ∧
        (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩
    · have h' : w ⟨a, ha⟩ ≠ w ⟨t, ht⟩ ∧ w ⟨b, hb⟩ ≠ w ⟨t, ht⟩ ∧ w ⟨a, ha⟩ ≠ w ⟨b, hb⟩ :=
        ⟨hw.ne h.1, hw.ne h.2.1, hw.ne h.2.2⟩
      rw [dif_pos h, dif_pos h', Option.map_some]
      simp only [DynamicCircuit.andCompute, mapWires, Circuit.andCompute, mapWiresC,
        mapWiresC_inverse_single hw]
      simp only [Circuit.single, Circuit.H, Circuit.T, Circuit.S, mapGate_inj hw, reg_singleton hw,
        reg_pair' hw]
    · have h' : ¬ (w ⟨a, ha⟩ ≠ w ⟨t, ht⟩ ∧ w ⟨b, hb⟩ ≠ w ⟨t, ht⟩ ∧ w ⟨a, ha⟩ ≠ w ⟨b, hb⟩) :=
        fun h' ↦ h ⟨fun e ↦ h'.1 (congrArg w e), fun e ↦ h'.2.1 (congrArg w e),
          fun e ↦ h'.2.2 (congrArg w e)⟩
      rw [dif_neg h, dif_neg h', Option.map_none]
  · rw [if_neg htt, if_neg (renQ_ne hw ht ht₂ htt), Option.map_none]

theorem andUncomputeOf_ren (q v a c v₂ : ℕ) (hq : q < m) (ha : a < m) (hc : c < m) :
    (andUncomputeOf? (n := m) q v a c v₂).map (mapWires w) =
      andUncomputeOf? (n := n) (renQ w q) v (renQ w a) (renQ w c) v₂ := by
  unfold andUncomputeOf?
  by_cases hvv : v = v₂
  · subst hvv
    simp only [if_true, wire_ren w ha, wire_ren w hc, wire_ren w hq, wire_m ha, wire_m hc,
      wire_m hq]
    by_cases h : (⟨a, ha⟩ : Fin m) ≠ ⟨c, hc⟩ ∧ (⟨a, ha⟩ : Fin m) ≠ ⟨q, hq⟩ ∧
        (⟨c, hc⟩ : Fin m) ≠ ⟨q, hq⟩
    · have h' : w ⟨a, ha⟩ ≠ w ⟨c, hc⟩ ∧ w ⟨a, ha⟩ ≠ w ⟨q, hq⟩ ∧ w ⟨c, hc⟩ ≠ w ⟨q, hq⟩ :=
        ⟨hw.ne h.1, hw.ne h.2.1, hw.ne h.2.2⟩
      rw [dif_pos h, dif_pos h', Option.map_some]
      simp only [DynamicCircuit.andUncompute, mapWires, Circuit.andUncomputeFixup, mapWiresC,
        DynamicCircuit.identity]
      simp only [Circuit.single, Circuit.H, Circuit.X, mapGate_inj hw, reg_singleton hw,
        QRegister.singleton_wires_apply, reg_pair' hw]
    · have h' : ¬ (w ⟨a, ha⟩ ≠ w ⟨c, hc⟩ ∧ w ⟨a, ha⟩ ≠ w ⟨q, hq⟩ ∧ w ⟨c, hc⟩ ≠ w ⟨q, hq⟩) :=
        fun h' ↦ h ⟨fun e ↦ h'.1 (congrArg w e), fun e ↦ h'.2.1 (congrArg w e),
          fun e ↦ h'.2.2 (congrArg w e)⟩
      rw [dif_neg h, dif_neg h', Option.map_none]
  · rw [if_neg hvv, if_neg hvv, Option.map_none]

/-- the greedy pairing fires for the renamed pair exactly when it fires for the pair -/
theorem pairHead_ren (i j : GInstr) (hi : i.wellFormed m = true) (hj : j.wellFormed m = true) :
    (pairHead? (n := m) i j).map (mapWires w) = pairHead? (n := n) (renG w i) (renG w j) := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v⟩ | ⟨a, c, v⟩) | ⟨q, v⟩ | ⟨a, c, v⟩ <;>
    rcases j with (q' | ⟨a', b', t'⟩ | ⟨c', t'⟩ | q' | q' | ⟨a', c'⟩ | ⟨q', v'⟩ | ⟨a', c', v'⟩) |
      ⟨q', v'⟩ | ⟨a', c', v'⟩ <;>
    first
      | rfl
      | (simp [GInstr.wellFormed, KInstr.wellFormed] at hi hj
         simp only [renG, renK, pairHead?]
         first
           | exact andComputeOf_ren hw _ _ _ _ (by omega) (by omega) (by omega) (by omega)
           | exact andUncomputeOf_ren hw _ _ _ _ _ (by omega) (by omega) (by omega))

/-! ## Lists -/

theorem translateGFrom_ren (k : ℕ) : ∀ (i : GInstr) (l : List GInstr), l.length ≤ k →
    wfG m (i :: l) = true →
    mapWires w (translateGFrom (n := m) i l) =
      translateGFrom (n := n) (renG w i) (l.map (renG w)) := by
  induction k with
  | zero =>
    intro i l hl hwf
    have h0 : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst h0
    simp only [List.map_nil, translateGFrom]
    exact translate1_ren hw i (wf_cons hwf).1
  | succ k ih =>
    intro i l hl hwf
    cases l with
    | nil =>
      simp only [List.map_nil, translateGFrom]
      exact translate1_ren hw i (wf_cons hwf).1
    | cons j rest =>
      obtain ⟨hi, hjr⟩ := wf_cons hwf
      obtain ⟨hj, hr⟩ := wf_cons hjr
      have hlen : rest.length ≤ k := by simpa using hl
      have hp := pairHead_ren hw i j hi hj
      cases hpm : pairHead? (n := m) i j with
      | none =>
        rw [hpm, Option.map_none] at hp
        simp only [List.map_cons, translateGFrom, hpm, ← hp, mapWires]
        rw [translate1_ren hw i hi, ih j rest hlen hjr]
      | some c =>
        rw [hpm, Option.map_some] at hp
        cases rest with
        | nil => simp only [List.map_cons, List.map_nil, translateGFrom, hpm, ← hp]
        | cons k' rest' =>
          simp only [List.map_cons, translateGFrom, hpm, ← hp, mapWires]
          rw [ih k' rest' (by simp at hlen; omega) hr]

/-- **R1.**  Renaming the wires of the translated program = translating the renamed list. -/
theorem translateG_ren (l : List GInstr) (hwf : wfG m l = true) :
    mapWires w (translateG (n := m) l) = translateG (n := n) (l.map (renG w)) := by
  cases l with
  | nil => simp only [List.map_nil, translateG, mapWires, mapWiresC, DynamicCircuit.identity]
  | cons i rest => exact translateGFrom_ren hw rest.length i rest le_rfl hwf

end One

end A4Proof
