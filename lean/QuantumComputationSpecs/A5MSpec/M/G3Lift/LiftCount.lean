/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proofs of the (count invariance of `mapWires`) and generic facts about `mapWires` for an injective
renaming.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G3Lift.Defs

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G3Lift

open LP1Spec

/-! ## Part 2 count -/

theorem count_mapGate {m n a k : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a) (ha : a ≤ n)
    (g' : PrimitiveGate k) (r : QRegister k m) :
    (mapGate w g' r).count g = (Circuit.gate g' r).count g := by
  unfold mapGate
  split_ifs with h hk
  · rfl
  · rfl
  · rw [Circuit.count_identity, Circuit.count_gate, if_neg]
    intro he
    have := congrArg Sigma.fst he
    simp only at this
    omega

theorem count_mapGate_le {m n a k : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a)
    (g' : PrimitiveGate k) (r : QRegister k m) :
    (mapGate w g' r).count g ≤ (Circuit.gate g' r).count g := by
  unfold mapGate
  split_ifs with h hk
  · exact le_rfl
  · exact le_rfl
  · rw [Circuit.count_identity]; exact Nat.zero_le _

theorem count_mapWiresC {m n a : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a) (ha : a ≤ n) :
    ∀ c : Circuit m, (mapWiresC w c).count g = c.count g
  | .identity => rfl
  | .gate g' r => count_mapGate w g ha g' r
  | .seq c₁ c₂ => by
      simp only [mapWiresC, Circuit.count_seq, count_mapWiresC w g ha c₁,
        count_mapWiresC w g ha c₂]

theorem count_mapWiresC_le {m n a : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a) :
    ∀ c : Circuit m, (mapWiresC w c).count g ≤ c.count g
  | .identity => le_rfl
  | .gate g' r => count_mapGate_le w g g' r
  | .seq c₁ c₂ => by
      simp only [mapWiresC, Circuit.count_seq]
      exact Nat.add_le_add (count_mapWiresC_le w g c₁) (count_mapWiresC_le w g c₂)

theorem count_mapWires' {V : Type} {m n a : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a)
    (ha : a ≤ n) (P : DynamicCircuit V m) : (mapWires w P).count g = P.count g := by
  induction P with
  | circuit c => simp only [mapWires, DynamicCircuit.count, count_mapWiresC w g ha c]
  | measure v r => rfl
  | qIf b t f iht ihf => simp only [mapWires, DynamicCircuit.count, iht, ihf]
  | seq p₁ p₂ ih₁ ih₂ => simp only [mapWires, DynamicCircuit.count, ih₁, ih₂]

theorem count_mapWires_le' {V : Type} {m n a : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a)
    (P : DynamicCircuit V m) : (mapWires w P).count g ≤ P.count g := by
  induction P with
  | circuit c => simp only [mapWires, DynamicCircuit.count]; exact count_mapWiresC_le w g c
  | measure v r => exact le_rfl
  | qIf b t f iht ihf =>
      simp only [mapWires, DynamicCircuit.count]
      exact max_le_max iht ihf
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [mapWires, DynamicCircuit.count]
      exact Nat.add_le_add ih₁ ih₂

/-! ## Injective renaming: gates move to the renamed register -/

theorem mapGate_inj {m n k : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w)
    (g : PrimitiveGate k) (r : QRegister k m) :
    mapGate w g r = .gate g ⟨r.wires.trans ⟨w, hw⟩⟩ := by
  unfold mapGate
  rw [dif_pos (show Function.Injective fun i ↦ w (r.wires i) from hw.comp r.wires.injective)]
  rfl

theorem reg_singleton {m n : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w) (a : Fin m) :
    (⟨(QRegister.singleton a).wires.trans ⟨w, hw⟩⟩ : QRegister 1 n) =
      QRegister.singleton (w a) := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  rfl

theorem reg_pair {m n : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w) (a b : Fin m)
    (h : a ≠ b) (h' : w a ≠ w b) :
    (⟨(QRegister.pair a b h).wires.trans ⟨w, hw⟩⟩ : QRegister 2 n) =
      QRegister.pair (w a) (w b) h' := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  fin_cases i <;> rfl

theorem mapWiresC_single {m n : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w)
    (g : PrimitiveGate 1) (a : Fin m) :
    mapWiresC w (Circuit.single g a) = Circuit.single g (w a) := by
  simp only [Circuit.single, mapWiresC, mapGate_inj hw, reg_singleton hw]

theorem mapWiresC_CNOT {m n : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w)
    (a b : Fin m) (h : a ≠ b) :
    mapWiresC w (Circuit.CNOT a b h) = Circuit.CNOT (w a) (w b) (hw.ne h) := by
  simp only [Circuit.CNOT, mapWiresC, mapGate_inj hw, reg_pair hw a b h (hw.ne h)]

theorem mapWiresC_inverse_single {m n : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w)
    (g : PrimitiveGate 1) (a : Fin m) :
    mapWiresC w (Circuit.single g a).inverse = (Circuit.single g (w a)).inverse := by
  cases g <;>
    simp only [Circuit.single, Circuit.inverse, Circuit.inverseGate, Circuit.sequence, mapWiresC,
      mapGate_inj hw, reg_singleton hw]

end G3Lift
