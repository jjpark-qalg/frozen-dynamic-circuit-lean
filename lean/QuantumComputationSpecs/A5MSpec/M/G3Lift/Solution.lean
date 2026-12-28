/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proofs of the statements of `G3Lift/Statement.lean` (same names).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G3Lift.LiftB1
public import QuantumComputationSpecs.A5MSpec.M.G3Lift.LiftG5
public import QuantumComputationSpecs.A5MSpec.M.G3Lift.LiftNaive

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G3Lift

open LP1Spec

/-! ## Part 1 -/

theorem naiveG5'_false : ¬ NaiveG5' := naiveG5'_false'

theorem realizesCleanSubroutine_of_cleanOn_frame {n : ℕ} {Var : Type} [DecidableEq Var] {k a : ℕ}
    (rT : QRegister k n) (rA : QRegister a n) (hd : rT.DisjointWires rA)
    (f : Equiv.Perm (Fin (2 ^ k))) (P : DynamicCircuit Var n)
    (g : BitAssignment n → BitAssignment n) (wr : Var → Prop)
    (hfix : ∀ β, (∀ j, β (rA j) = 0) → ∀ x : Wire n, (∀ i, rT i ≠ x) → (∀ j, rA j ≠ x) →
      g β x = β x)
    (hg : ∀ β, (∀ j, β (rA j) = 0) → (∀ j, g β (rA j) = 0) ∧ localIdx rT (g β) = f (localIdx rT β))
    (h : RealizesCleanOn P (fun β ↦ ∀ j, β (rA j) = 0) g wr) :
    RealizesCleanSubroutine rT rA hd (permutationUnitary f) P.compile :=
  realizesCleanSubroutine_of_cleanOn_frame' rT rA hd f P g wr hfix hg h

/-- Non-vacuity check (extra, not a statement theorem): the G5 (with `hcover`) is a
corollary of G5'', because with a cover there is no bystander wire. -/
theorem realizesCleanSubroutine_of_cleanOn_via_frame {n : ℕ} {Var : Type} [DecidableEq Var]
    {k a : ℕ} (rT : QRegister k n) (rA : QRegister a n) (hd : rT.DisjointWires rA)
    (hcover : ∀ w : Wire n, (∃ i, rT i = w) ∨ (∃ j, rA j = w))
    (f : Equiv.Perm (Fin (2 ^ k))) (P : DynamicCircuit Var n)
    (g : BitAssignment n → BitAssignment n) (wr : Var → Prop)
    (hg : ∀ β, (∀ j, β (rA j) = 0) → (∀ j, g β (rA j) = 0) ∧ localIdx rT (g β) = f (localIdx rT β))
    (h : RealizesCleanOn P (fun β ↦ ∀ j, β (rA j) = 0) g wr) :
    RealizesCleanSubroutine rT rA hd (permutationUnitary f) P.compile :=
  realizesCleanSubroutine_of_cleanOn_frame rT rA hd f P g wr
    (fun _ _ x h1 h2 ↦ by
      rcases hcover x with ⟨i, e⟩ | ⟨j, e⟩
      · exact absurd e (h1 i)
      · exact absurd e (h2 j)) hg h

/-! ## Part 2 -/

theorem count_mapWires {V : Type} {m n a : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a)
    (ha : a ≤ n) (P : DynamicCircuit V m) : (mapWires w P).count g = P.count g :=
  count_mapWires' w g ha P

theorem count_mapWires_le {V : Type} {m n a : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate a)
    (P : DynamicCircuit V m) : (mapWires w P).count g ≤ P.count g :=
  count_mapWires_le' w g P

/-! ## Part 3 -/

theorem block_realizes_lift {n : ℕ} (w : Fin 108 → Fin n) (hw : Function.Injective w)
    (F : ℕ → ℕ) :
    RealizesWithDebt (mapWires w BAddC0.program) (fun β ↦ BAddC0.valid F (pull w β))
      (liftMap w BAddC0.g) BAddC0.wr noDebt (fun σ γ ↦ BAddC0.debt F σ (pull w γ)) :=
  block_realizes_lift' w hw F

theorem g_injOn_lift {n : ℕ} (w : Fin 108 → Fin n) (hw : Function.Injective w) (F : ℕ → ℕ) :
    ∀ β β', BAddC0.valid F (pull w β) → BAddC0.valid F (pull w β') →
      liftMap w BAddC0.g β = liftMap w BAddC0.g β' → β = β' :=
  g_injOn_lift' w hw F

theorem block_count_lift {n : ℕ} (w : Fin 108 → Fin n) :
    (mapWires w BAddC0.program).count PrimitiveGate.T = 4 * 45 ∧
      (mapWires w BAddC0.program).count PrimitiveGate.TOFF = 0 := by
  have hn : 1 ≤ n := (w 0).pos
  refine ⟨?_, ?_⟩
  · rw [count_mapWires w PrimitiveGate.T hn, BAddC0.block_count_T]
  · have := count_mapWires_le w PrimitiveGate.TOFF BAddC0.program
    rw [BAddC0.block_count_TOFF] at this
    omega

theorem placeFun_injective {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n)
    (hdisj : rData.DisjointWires rAnc) : Function.Injective (placeFun rData rAnc) := by
  have hd : Disjoint (Set.range rData.wires) (Set.range rAnc.wires) := hdisj
  intro q q' h
  apply Fin.ext
  unfold placeFun at h
  split_ifs at h
  all_goals first
    | (have := congrArg Fin.val (rData.wires.injective h); simp only [Fin.mk.injEq] at this;
        omega)
    | (have := congrArg Fin.val (rAnc.wires.injective h); simp only [Fin.mk.injEq] at this;
        omega)
    | exact (Set.disjoint_left.mp hd ⟨_, rfl⟩ ⟨_, h.symm⟩).elim
    | exact (Set.disjoint_left.mp hd ⟨_, rfl⟩ ⟨_, h⟩).elim

theorem block_realizes_placed {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n)
    (hdisj : rData.DisjointWires rAnc) (F : ℕ → ℕ) :
    RealizesWithDebt (mapWires (placeFun rData rAnc) BAddC0.program)
      (fun β ↦ BAddC0.valid F (pull (placeFun rData rAnc) β))
      (liftMap (placeFun rData rAnc) BAddC0.g) BAddC0.wr noDebt
      (fun σ γ ↦ BAddC0.debt F σ (pull (placeFun rData rAnc) γ)) :=
  block_realizes_lift _ (placeFun_injective rData rAnc hdisj) F

theorem block_count_placed {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n) :
    (mapWires (placeFun rData rAnc) BAddC0.program).count PrimitiveGate.T = 4 * 45 ∧
      (mapWires (placeFun rData rAnc) BAddC0.program).count PrimitiveGate.TOFF = 0 :=
  block_count_lift _

theorem placeFun_canonical : placeFun BAddC0.rData BAddC0.rAnc = id := by
  funext q
  apply Fin.ext
  unfold placeFun
  split_ifs with h1 h2
  · change (dite _ _ _ : Fin 108).val = q.val
    split
    · rename_i h; exact absurd (show 25 + q.val < 25 from h) (by omega)
    · show 25 + q.val - 25 = q.val; omega
  · change (dite _ _ _ : Fin 108).val = q.val
    split
    · show 25 + (q.val - 25) = q.val; omega
    · rename_i h; exact absurd (show q.val - 25 < 25 by omega) h
  · change 50 + (q.val - 50) = q.val
    omega

/-! ## Non-vacuity checks (extra theorems, not statement theorems) -/

theorem mapWiresC_id {m : ℕ} : ∀ c : Circuit m, mapWiresC (id : Fin m → Fin m) c = c
  | .identity => rfl
  | .gate g r => by
      rw [mapWiresC, mapGate_inj Function.injective_id]
      congr 1
  | .seq c₁ c₂ => by rw [mapWiresC, mapWiresC_id c₁, mapWiresC_id c₂]

theorem mapWires_id {V : Type} {m : ℕ} (P : DynamicCircuit V m) :
    mapWires (id : Fin m → Fin m) P = P := by
  induction P with
  | circuit c => rw [mapWires, mapWiresC_id]
  | measure v r =>
      rw [mapWires]
      congr 1
      apply QRegister.ext
      apply Function.Embedding.ext
      intro i
      rw [Subsingleton.elim i 0]
      rfl
  | qIf b t f iht ihf => rw [mapWires, iht, ihf]
  | seq p₁ p₂ ih₁ ih₂ => rw [mapWires, ih₁, ih₂]

theorem liftMap_id {m : ℕ} (g : BitAssignment m → BitAssignment m) :
    liftMap (id : Fin m → Fin m) g = g := by
  funext β
  exact (eq_push (w := id) (g β) (g β) β rfl fun x hx ↦ absurd rfl (hx x)).symm

/-- At `n = 108`, `w = id` the lifted theorem is literally the B1. -/
theorem block_realizes_of_lift_id (F : ℕ → ℕ) :
    RealizesWithDebt BAddC0.program (BAddC0.valid F) BAddC0.g BAddC0.wr noDebt (BAddC0.debt F) := by
  have h := block_realizes_lift (id : Fin 108 → Fin 108) Function.injective_id F
  rw [mapWires_id, liftMap_id] at h
  exact h

end G3Lift
