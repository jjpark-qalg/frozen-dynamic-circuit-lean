/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step (c) for B1 — debt shape. Copies (same bodies, other names) of the definitions of
`LP1Spec/BAddC0.lean` that B1 needs (`regVal`, `yW`, `bW`, `sW`, `c0W`, `scratchW`, `recVar`, `wr`,
`M25`, `bNew`, `g`, `valid`, `debt`, `recBit`), because `LP1Proof/BAddC0.lean` imports this module.
`BAddC0.lean` uses the results by definitional unfolding.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Syntax

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof.B1

open LP1Spec LP1Proof

def regV {n k : ℕ} (ws : Fin k → Wire n) (β : BitAssignment n) : ℕ :=
  ∑ i : Fin k, (β (ws i)).val * 2 ^ (i : ℕ)

def regW {n k : ℕ} (ws : Fin k → Wire n) (v : ℕ) (β : BitAssignment n) : BitAssignment n :=
  fun w ↦ match (List.finRange k).find? (fun i ↦ decide (ws i = w)) with
    | some i => if v.testBit i then 1 else 0
    | none => β w

def rBit {Var : Type} (σ : Store Var) (v : Var) : ZMod 2 := if σ v = 1 then 1 else 0

def yW (i : Fin 25) : Wire 108 := ⟨i.val, by omega⟩
def bW (i : Fin 25) : Wire 108 := ⟨25 + i.val, by omega⟩
def sW : Wire 108 := 24
def c0W : Fin 23 → Wire 108 :=
  ![79, 98, 97, 67, 83, 96, 95, 94, 60, 62, 61, 66, 65, 99, 75, 59, 58, 56, 102, 103, 54, 104, 105]
def scratchW : Fin 6 → Wire 108 := ![51, 52, 53, 101, 106, 107]
def recVar (i : Fin 23) : ℕ := 81 + i
def wr (v : ℕ) : Prop := v = 0 ∨ (81 ≤ v ∧ v < 104)
def M25 : ℕ := 2 ^ 25 - 1
def bNew (β : BitAssignment 108) : ℕ :=
  ((regV bW β ^^^ (β sW).val * M25) + regV c0W β) % 2 ^ 25
def g (β : BitAssignment 108) : BitAssignment 108 :=
  regW c0W 0 (regW bW (bNew β) β)
def valid (F : ℕ → ℕ) (β : BitAssignment 108) : Prop :=
  regV c0W β = F (regV yW β) % 2 ^ 23 ∧ ∀ j, β (scratchW j) = 0
def debt (F : ℕ → ℕ) : Debt ℕ 108 := fun σ γ ↦
  ∑ i : Fin 23, rBit σ (recVar i) * (if (F (regV yW γ)).testBit i then 1 else 0)

/-- The record function used with `LP1Proof.chain`: bit `v - 81` of `F(y)`. -/
def rec (F : ℕ → ℕ) (v : ℕ) (γ : BitAssignment 108) : ZMod 2 :=
  if 81 ≤ v ∧ v < 104 then (if (F (regV yW γ)).testBit (v - 81) then 1 else 0) else 0

/-- Constant part of the record debt: `0` (no record is measured complemented in this block). -/
def cst : ℕ → ZMod 2 := fun _ ↦ 0

/-- Debt of one code. -/
def cdebt (F : ℕ → ℕ) (σ : Store ℕ) (γ : BitAssignment 108) : Cd → ZMod 2
  | .hm v a => if a < 108 then (if σ v = 1 then 1 else 0) * rec F v γ else 0
  | _ => 0

theorem pc_debt_eq (F : ℕ → ℕ) (σ : Store ℕ) (γ : BitAssignment 108) (c : Cd) :
    (toPc c).debt (rec F) cst σ γ = cdebt F σ γ c := by
  cases c with
  | cx c t => by_cases h : c < 108 ∧ t < 108 ∧ c ≠ t <;> simp [toPc, h, Pc.debt, cdebt]
  | x q => by_cases h : q < 108 <;> simp [toPc, h, Pc.debt, cdebt]
  | ac c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPc, dif_pos h]; rfl
    · rw [toPc, dif_neg h]; rfl
  | au c₁ c₂ a =>
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPc, dif_pos h]; rfl
    · rw [toPc, dif_neg h]; rfl
  | hm v a =>
    by_cases h : a < 108 <;> simp [toPc, h, Pc.debt, cdebt, hmrDebt, cst]

theorem ndL_map (F : ℕ → ℕ) (σ : Store ℕ) (γ : BitAssignment 108) : ∀ l : List Cd,
    ndL (rec F) cst (l.map toPc) σ γ = (l.map (cdebt F σ γ)).sum
  | [] => rfl
  | c :: l => by
      simp only [List.map_cons, ndL, List.sum_cons, pc_debt_eq, ndL_map F σ γ l]

/-- Record variables of the `hm` codes. -/
def hmv : Cd → Option ℕ
  | .hm v a => if a < 108 then some v else none
  | _ => none

theorem sum_cdebt_eq (F : ℕ → ℕ) (σ : Store ℕ) (γ : BitAssignment 108) : ∀ l : List Cd,
    (l.map (cdebt F σ γ)).sum =
      ((l.filterMap hmv).map fun v ↦ (if σ v = 1 then (1 : ZMod 2) else 0) * rec F v γ).sum
  | [] => rfl
  | c :: l => by
      have ih := sum_cdebt_eq F σ γ l
      cases c with
      | hm v a =>
        by_cases ha : a < 108
        · simp [cdebt, hmv, ha, List.filterMap_cons, ih]
        · simp [cdebt, hmv, ha, List.filterMap_cons, ih]
      | _ => simp [cdebt, hmv, List.filterMap_cons, ih]

theorem codes_hmv_perm :
    (codes.filterMap hmv).Perm (List.ofFn fun i : Fin 23 ↦ 81 + i.val) := by
  decide

/-- **(c)** The accumulated record debt of the pieces is exactly `debt F` (the constant part
`cst` is `0`, and the record variables of the block are a permutation of `81, …, 103`). -/
theorem ndL_eq_debt (F : ℕ → ℕ) (σ : Store ℕ) (γ : BitAssignment 108) :
    ndL (rec F) cst ps σ γ = debt F σ γ := by
  rw [ps, ndL_map, sum_cdebt_eq, (codes_hmv_perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
  unfold debt
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp, rBit, recVar, rec]
  have h1 : 81 ≤ 81 + i.val ∧ 81 + i.val < 104 := by omega
  rw [if_pos h1, Nat.add_sub_cancel_left]
  rfl

end LP1Proof.B1
