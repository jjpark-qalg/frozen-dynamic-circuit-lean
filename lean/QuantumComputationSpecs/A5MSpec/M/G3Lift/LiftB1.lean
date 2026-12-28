/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of the transport of B1 (`LP1Spec.BAddC0.block_realizes`) to any `n` and any injective `w : Fin
108 → Fin n` at the level of pieces (`LP1Proof.Pc`), reusing the existing 108-wire certificates once
(`translate_block_eq` by `rfl`, `run_valid`, `runL_eq_g`, `ndL_eq_debt`). No new `decide`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G3Lift.LiftCount

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G3Lift

open LP1Spec LP1Proof LP1Proof.B1

/-! ## `pull` / `push` for an injective placement -/

section PullPush
variable {m n : ℕ} {w : Fin m → Fin n}

theorem pull_push (hw : Function.Injective w) (γ : BitAssignment m) (β : BitAssignment n) :
    pull w (push w γ β) = γ := by
  funext i
  have h : ∃ j, w j = w i := ⟨i, rfl⟩
  simp only [pull, push, dif_pos h]
  rw [hw h.choose_spec]

theorem push_of_not (γ : BitAssignment m) (β : BitAssignment n) (x : Fin n)
    (hx : ∀ i, w i ≠ x) : push w γ β x = β x := by
  have h : ¬ ∃ i, w i = x := fun ⟨i, e⟩ ↦ hx i e
  simp only [push, dif_neg h]

theorem eq_push (γ' : BitAssignment n) (γ : BitAssignment m) (β : BitAssignment n)
    (h1 : pull w γ' = γ) (h2 : ∀ x, (∀ i, w i ≠ x) → γ' x = β x) : γ' = push w γ β := by
  funext x
  by_cases h : ∃ i, w i = x
  · simp only [push, dif_pos h]
    rw [← h1, pull, h.choose_spec]
  · simp only [push, dif_neg h]
    exact h2 x fun i e ↦ h ⟨i, e⟩

theorem pull_update (hw : Function.Injective w) (β : BitAssignment n) (a : Fin m) (x : ZMod 2) :
    pull w (Function.update β (w a) x) = Function.update (pull w β) a x := by
  funext i
  by_cases h : i = a
  · subst h; simp [pull]
  · simp [pull, Function.update_of_ne h, Function.update_of_ne (hw.ne h)]

end PullPush

/-! ## Lifted codes -/

variable {n : ℕ} (w : Fin 108 → Fin n) (hw : Function.Injective w)

/-- The piece of a code placed through `w` (same well-formedness test as `toPc`). -/
def toPcW : Cd → Pc n
  | .cx c t =>
      if h : c < 108 ∧ t < 108 ∧ c ≠ t then
        .perm (Circuit.CNOT (w ⟨c, h.1⟩) (w ⟨t, h.2.1⟩)
            (hw.ne fun e ↦ h.2.2 (congrArg Fin.val e)))
          (cnotPerm (w ⟨c, h.1⟩) (w ⟨t, h.2.1⟩)) (eval_CNOT _ _ _)
      else .idle
  | .x q => if h : q < 108 then .perm (Circuit.X (w ⟨q, h⟩)) (xPerm (w ⟨q, h⟩)) (eval_X _)
      else .idle
  | .ac c₁ c₂ a =>
      if h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then
        .andC (w ⟨c₁, h.1⟩) (w ⟨c₂, h.2.1⟩) (w ⟨a, h.2.2.1⟩)
          (hw.ne fun e ↦ h.2.2.2.1 (congrArg Fin.val e))
          (hw.ne fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e))
          (hw.ne fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e))
      else .idle
  | .au c₁ c₂ a =>
      if h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then
        .andU (w ⟨c₁, h.1⟩) (w ⟨c₂, h.2.1⟩) (w ⟨a, h.2.2.1⟩)
          (hw.ne fun e ↦ h.2.2.2.1 (congrArg Fin.val e))
          (hw.ne fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e))
          (hw.ne fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e))
      else .idle
  | .hm v a => if h : a < 108 then .hmr v (w ⟨a, h⟩) else .idle

/-! ### Classical action -/

theorem toPcW_map (c : Cd) (β : BitAssignment n) :
    pull w ((toPcW w hw c).map β) = (toPc c).map (pull w β) ∧
      ∀ x, (∀ i, w i ≠ x) → (toPcW w hw c).map β x = β x := by
  cases c with
  | cx c t =>
    by_cases h : c < 108 ∧ t < 108 ∧ c ≠ t
    · have hne : (⟨c, h.1⟩ : Fin 108) ≠ ⟨t, h.2.1⟩ := fun e ↦ h.2.2 (congrArg Fin.val e)
      simp only [toPcW, toPc, dif_pos h, Pc.map]
      rw [cnotPerm_apply_of_ne (hw.ne hne), cnotPerm_apply_of_ne hne, pull_update hw]
      exact ⟨rfl, fun x hx ↦ Function.update_of_ne (fun e ↦ hx _ e.symm) _ _⟩
    · simp only [toPcW, toPc, dif_neg h, Pc.map]
      exact ⟨rfl, fun _ _ ↦ rfl⟩
  | x q =>
    by_cases h : q < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.map, xPerm_apply]
      rw [pull_update hw]
      exact ⟨rfl, fun x hx ↦ Function.update_of_ne (fun e ↦ hx _ e.symm) _ _⟩
    · simp only [toPcW, toPc, dif_neg h, Pc.map]
      exact ⟨rfl, fun _ _ ↦ rfl⟩
  | ac c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · have h3 : (⟨c₁, h.1⟩ : Fin 108) ≠ ⟨c₂, h.2.1⟩ ∧ (⟨c₁, h.1⟩ : Fin 108) ≠ ⟨a, h.2.2.1⟩ ∧
          (⟨c₂, h.2.1⟩ : Fin 108) ≠ ⟨a, h.2.2.1⟩ :=
        ⟨fun e ↦ h.2.2.2.1 (congrArg Fin.val e), fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e),
          fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e)⟩
      simp only [toPcW, toPc, dif_pos h, Pc.map]
      rw [toffPerm_apply_of_ne ⟨hw.ne h3.1, hw.ne h3.2.1, hw.ne h3.2.2⟩, toffPerm_apply_of_ne h3,
        pull_update hw]
      exact ⟨rfl, fun x hx ↦ Function.update_of_ne (fun e ↦ hx _ e.symm) _ _⟩
    · simp only [toPcW, toPc, dif_neg h, Pc.map]
      exact ⟨rfl, fun _ _ ↦ rfl⟩
  | au c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · have h3 : (⟨c₁, h.1⟩ : Fin 108) ≠ ⟨c₂, h.2.1⟩ ∧ (⟨c₁, h.1⟩ : Fin 108) ≠ ⟨a, h.2.2.1⟩ ∧
          (⟨c₂, h.2.1⟩ : Fin 108) ≠ ⟨a, h.2.2.1⟩ :=
        ⟨fun e ↦ h.2.2.2.1 (congrArg Fin.val e), fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e),
          fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e)⟩
      simp only [toPcW, toPc, dif_pos h, Pc.map]
      rw [toffPerm_apply_of_ne ⟨hw.ne h3.1, hw.ne h3.2.1, hw.ne h3.2.2⟩, toffPerm_apply_of_ne h3,
        pull_update hw]
      exact ⟨rfl, fun x hx ↦ Function.update_of_ne (fun e ↦ hx _ e.symm) _ _⟩
    · simp only [toPcW, toPc, dif_neg h, Pc.map]
      exact ⟨rfl, fun _ _ ↦ rfl⟩
  | hm v a =>
    by_cases h : a < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.map]
      rw [pull_update hw]
      exact ⟨rfl, fun x hx ↦ Function.update_of_ne (fun e ↦ hx _ e.symm) _ _⟩
    · simp only [toPcW, toPc, dif_neg h, Pc.map]
      exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- The lifted record function. -/
def recW (R : ℕ → BitAssignment 108 → ZMod 2) : ℕ → BitAssignment n → ZMod 2 :=
  fun v β ↦ R v (pull w β)

theorem toPcW_ok (R : ℕ → BitAssignment 108 → ZMod 2) (K : ℕ → ZMod 2) (c : Cd)
    (β : BitAssignment n) :
    (toPcW w hw c).ok (recW w R) K β ↔ (toPc c).ok R K (pull w β) := by
  cases c with
  | cx c t =>
    by_cases h : c < 108 ∧ t < 108 ∧ c ≠ t
    · simp only [toPcW, toPc, dif_pos h, Pc.ok]
    · simp only [toPcW, toPc, dif_neg h, Pc.ok]
  | x q =>
    by_cases h : q < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.ok]
    · simp only [toPcW, toPc, dif_neg h, Pc.ok]
  | ac c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · simp only [toPcW, toPc, dif_pos h, Pc.ok, pull]
    · simp only [toPcW, toPc, dif_neg h, Pc.ok]
  | au c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · simp only [toPcW, toPc, dif_pos h, Pc.ok, pull]
    · simp only [toPcW, toPc, dif_neg h, Pc.ok]
  | hm v a =>
    by_cases h : a < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.ok, pull, recW]
    · simp only [toPcW, toPc, dif_neg h, Pc.ok]

theorem toPcW_debt (R : ℕ → BitAssignment 108 → ZMod 2) (K : ℕ → ZMod 2) (c : Cd)
    (σ : Store ℕ) (γ : BitAssignment n) :
    (toPcW w hw c).debt (recW w R) K σ γ = (toPc c).debt R K σ (pull w γ) := by
  cases c with
  | cx c t =>
    by_cases h : c < 108 ∧ t < 108 ∧ c ≠ t
    · simp only [toPcW, toPc, dif_pos h, Pc.debt]
    · simp only [toPcW, toPc, dif_neg h, Pc.debt]
  | x q =>
    by_cases h : q < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.debt]
    · simp only [toPcW, toPc, dif_neg h, Pc.debt]
  | ac c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · simp only [toPcW, toPc, dif_pos h, Pc.debt]
    · simp only [toPcW, toPc, dif_neg h, Pc.debt]
  | au c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · simp only [toPcW, toPc, dif_pos h, Pc.debt]
    · simp only [toPcW, toPc, dif_neg h, Pc.debt]
  | hm v a =>
    by_cases h : a < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.debt, hmrDebt, recW]
    · simp only [toPcW, toPc, dif_neg h, Pc.debt]

theorem toPcW_hmr (c : Cd) (v : ℕ) (a' : Wire n) (h : toPcW w hw c = .hmr v a') :
    ∃ (a : ℕ) (ha : a < 108), c = .hm v a ∧ a' = w ⟨a, ha⟩ := by
  cases c with
  | cx c t =>
    by_cases h' : c < 108 ∧ t < 108 ∧ c ≠ t
    · rw [toPcW, dif_pos h'] at h; cases h
    · rw [toPcW, dif_neg h'] at h; cases h
  | x q =>
    by_cases h' : q < 108
    · rw [toPcW, dif_pos h'] at h; cases h
    · rw [toPcW, dif_neg h'] at h; cases h
  | ac c₁ c₂ a =>
    by_cases h' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPcW, dif_pos h'] at h; cases h
    · rw [toPcW, dif_neg h'] at h; cases h
  | au c₁ c₂ a =>
    by_cases h' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPcW, dif_pos h'] at h; cases h
    · rw [toPcW, dif_neg h'] at h; cases h
  | hm v' b =>
    by_cases h' : b < 108
    · rw [toPcW, dif_pos h'] at h; cases h; exact ⟨b, h', rfl, rfl⟩
    · rw [toPcW, dif_neg h'] at h; cases h

theorem toPc_hm (v a : ℕ) (ha : a < 108) : toPc (.hm v a) = .hmr v ⟨a, ha⟩ := by
  rw [toPc, dif_pos ha]

/-! ### Lists of codes -/

theorem runL_lift : ∀ (l : List Cd) (β : BitAssignment n),
    pull w (runL (l.map (toPcW w hw)) β) = runL (l.map toPc) (pull w β) ∧
      ∀ x, (∀ i, w i ≠ x) → runL (l.map (toPcW w hw)) β x = β x
  | [], β => ⟨rfl, fun _ _ ↦ rfl⟩
  | c :: l, β => by
    obtain ⟨h1, h2⟩ := toPcW_map w hw c β
    obtain ⟨i1, i2⟩ := runL_lift l ((toPcW w hw c).map β)
    simp only [List.map_cons, runL, Function.comp_apply]
    refine ⟨by rw [i1, h1], fun x hx ↦ by rw [i2 x hx, h2 x hx]⟩

theorem okL_lift (R : ℕ → BitAssignment 108 → ZMod 2) (K : ℕ → ZMod 2) :
    ∀ (l : List Cd) (β : BitAssignment n),
      okL (recW w R) K (l.map (toPcW w hw)) β ↔ okL R K (l.map toPc) (pull w β)
  | [], _ => Iff.rfl
  | c :: l, β => by
    simp only [List.map_cons, okL]
    rw [toPcW_ok w hw R K c β, okL_lift R K l, (toPcW_map w hw c β).1]

theorem ndL_lift (R : ℕ → BitAssignment 108 → ZMod 2) (K : ℕ → ZMod 2) (σ : Store ℕ) :
    ∀ (l : List Cd) (γ : BitAssignment n),
      ndL (recW w R) K (l.map (toPcW w hw)) σ γ = ndL R K (l.map toPc) σ (pull w γ)
  | [], _ => rfl
  | c :: l, γ => by
    simp only [List.map_cons, ndL]
    rw [toPcW_debt w hw R K c σ γ, ndL_lift R K σ l γ]

theorem goodL_lift (R : ℕ → BitAssignment 108 → ZMod 2) :
    ∀ l : List Cd, GoodL R (l.map toPc) → GoodL (recW w R) (l.map (toPcW w hw))
  | [], _ => trivial
  | c :: l, hG => by
    obtain ⟨hGp, hGinv, hGl⟩ := hG
    refine ⟨?_, ?_, goodL_lift R l hGl⟩
    · intro v a' hva
      obtain ⟨a, ha, rfl, rfl⟩ := toPcW_hmr w hw c v a' hva
      obtain ⟨hv0, hfresh, hrec⟩ := hGp v ⟨a, ha⟩ (toPc_hm v a ha)
      refine ⟨hv0, ?_, ?_⟩
      · intro a'' hmem
        obtain ⟨c', hc', he⟩ := List.mem_map.mp hmem
        obtain ⟨b, hb, rfl, rfl⟩ := toPcW_hmr w hw c' v a'' he
        exact hfresh ⟨b, hb⟩ (List.mem_map.mpr ⟨_, hc', toPc_hm v b hb⟩)
      · intro u β x
        simp only [recW]
        rw [pull_update hw, hrec]
    · intro u β
      simp only [recW]
      rw [(toPcW_map w hw c β).1, hGinv]

/-! ### Syntax: renaming the output program = lifted pieces -/

theorem reg_pair' {m : ℕ} {w : Fin m → Fin n} (hw : Function.Injective w) (a b : Fin m)
    (h : a ≠ b) :
    (⟨(QRegister.pair a b h).wires.trans ⟨w, hw⟩⟩ : QRegister 2 n) =
      QRegister.pair (w a) (w b) (hw.ne h) := reg_pair hw a b h (hw.ne h)

theorem mapWires_dyn (c : Cd) : mapWires w (toPc c).dyn = (toPcW w hw c).dyn := by
  cases c with
  | cx c t =>
    by_cases h : c < 108 ∧ t < 108 ∧ c ≠ t
    · simp only [toPcW, toPc, dif_pos h, Pc.dyn, mapWires, mapWiresC_CNOT hw]
    · simp only [toPcW, toPc, dif_neg h, Pc.dyn]; rfl
  | x q =>
    by_cases h : q < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.dyn, mapWires]
      rw [mapWiresC_single hw]
    · simp only [toPcW, toPc, dif_neg h, Pc.dyn]; rfl
  | ac c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · simp only [toPcW, toPc, dif_pos h, Pc.dyn, DynamicCircuit.andCompute, mapWires,
        Circuit.andCompute, mapWiresC, mapWiresC_inverse_single hw]
      simp only [Circuit.single, Circuit.H, Circuit.T, Circuit.S, mapGate_inj hw, reg_singleton hw,
        reg_pair' hw]
    · simp only [toPcW, toPc, dif_neg h, Pc.dyn]; rfl
  | au c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · simp only [toPcW, toPc, dif_pos h, Pc.dyn, DynamicCircuit.andUncompute, mapWires,
        Circuit.andUncomputeFixup, mapWiresC]
      simp only [Circuit.single, Circuit.H, Circuit.X, mapGate_inj hw, reg_singleton hw,
        QRegister.singleton_wires_apply, reg_pair' hw]
    · simp only [toPcW, toPc, dif_neg h, Pc.dyn]; rfl
  | hm v a =>
    by_cases h : a < 108
    · simp only [toPcW, toPc, dif_pos h, Pc.dyn, hmrDeferred, mapWires, mapWiresC]
      simp only [Circuit.single, Circuit.H, Circuit.X, mapGate_inj hw, reg_singleton hw,
        QRegister.singleton_wires_apply]
    · simp only [toPcW, toPc, dif_neg h, Pc.dyn]; rfl

theorem mapWires_seqT : ∀ l : List Cd,
    mapWires w (seqT (l.map toPc)) = seqT (l.map (toPcW w hw))
  | [] => rfl
  | [c] => by simp only [List.map_cons, List.map_nil, seqT, mapWires_dyn w hw c]
  | c :: d :: l => by
    have ih := mapWires_seqT (d :: l)
    simp only [List.map_cons] at ih ⊢
    simp only [seqT, mapWires, mapWires_dyn w hw c]
    rw [← ih]

/-! ## Part 3 main results -/

include hw in
theorem block_realizes_lift' (F : ℕ → ℕ) :
    RealizesWithDebt (mapWires w BAddC0.program) (fun β ↦ BAddC0.valid F (pull w β))
      (liftMap w BAddC0.g) BAddC0.wr noDebt (fun σ γ ↦ BAddC0.debt F σ (pull w γ)) := by
  have hW : ∀ v a, Pc.hmr v a ∈ codes.map (toPcW w hw) → B1.wr v := by
    intro v a' hmem
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hmem
    obtain ⟨a, ha, rfl, rfl⟩ := toPcW_hmr w hw c v a' he
    exact Or.inr (codes_hmv_range v (List.mem_filterMap.mpr
      ⟨_, hc, hmv_of_hmr _ v ⟨a, ha⟩ (toPc_hm v a ha)⟩))
  have hc := chain (recW w (rec F)) cst B1.wr (Or.inl rfl) (codes.map (toPcW w hw))
    (fun β ↦ B1.valid F (pull w β)) noDebt
    (goodL_lift w hw (rec F) codes (goodL_codes F codes codes_good codes_hmv_nodup
      codes_hmv_range)) hW
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun β hβ ↦ (okL_lift w hw (rec F) cst codes β).2 (run_valid F (pull w β) hβ).1)
  have h1 := realizesWithDebt_congr_out hc.1
    (φout' := fun σ γ ↦ B1.debt F σ (pull w γ)) (fun σ γ _ ↦ by
      rw [ndL_lift w hw (rec F) cst σ codes γ]
      rw [← ndL_eq_debt F σ (pull w γ)]; simp [noDebt, ps])
  have h2 := realizesWithDebt_congr_map h1 (g' := liftMap w B1.g) (fun β hβ ↦ by
    obtain ⟨r1, r2⟩ := runL_lift w hw codes β
    refine eq_push _ _ _ ?_ r2
    rw [r1]
    exact runL_eq_g F (pull w β) hβ)
  have hwp : wp (mapWires w BAddC0.program).compile =
      wp (seqL (codes.map (toPcW w hw))).compile := by
    rw [← wp_seqT_eq, ← mapWires_seqT w hw codes]
    have : BAddC0.program = seqT (codes.map toPc) := translate_block_eq
    rw [this]
  exact realizesWithDebt_of_wp_eq hwp h2

include hw in
theorem g_injOn_lift' (F : ℕ → ℕ) :
    ∀ β β', BAddC0.valid F (pull w β) → BAddC0.valid F (pull w β') →
      liftMap w BAddC0.g β = liftMap w BAddC0.g β' → β = β' := by
  intro β β' hv hv' he
  have hp : pull w β = pull w β' := by
    apply BAddC0.g_injOn F _ _ hv hv'
    have := congrArg (pull w) he
    simpa only [liftMap, pull_push hw] using this
  funext x
  by_cases hx : ∃ i, w i = x
  · obtain ⟨i, rfl⟩ := hx
    exact congrFun hp i
  · have h1 := push_of_not (w := w) (BAddC0.g (pull w β)) β x fun i e ↦ hx ⟨i, e⟩
    have h2 := push_of_not (w := w) (BAddC0.g (pull w β')) β' x fun i e ↦ hx ⟨i, e⟩
    have := congrFun he x
    simp only [liftMap] at this
    rw [← h1, ← h2, this]

end G3Lift
