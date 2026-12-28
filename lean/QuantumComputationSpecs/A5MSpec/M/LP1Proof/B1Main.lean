/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step (b) for B1 — the classical facts on valid inputs, from the checked symbolic run (`B1Run.lean`)
and the carry-chain arithmetic (`B1Arith.lean`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Arith

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof.B1

open LP1Spec LP1Proof

/-! ## Table facts -/

theorem T_inp : ∀ w < 108, T[w]? = some (.inp w) := by decide +kernel

theorem T_one : T[108]? = some .one := by decide +kernel

theorem av_inp (β₀ : BitAssignment 108) (w : Fin 108) : av T β₀ w.val = β₀ w := by
  rw [av_spec T β₀ w.val _ (T_inp w.val w.isLt) (by simp [AD.idx])]
  simp [dv, w.isLt]

theorem av_one (β₀ : BitAssignment 108) : av T β₀ 108 = 1 := by
  rw [av_spec T β₀ 108 _ T_one (by simp [AD.idx])]
  rfl

theorem fev_single (β₀ : BitAssignment 108) (w : Fin 108) : fev T β₀ [w.val] = β₀ w := by
  simp [fev, av_inp]

theorem av_mul (β₀ : BitAssignment 108) (k : ℕ) (f g : List ℕ) (h : T[k]? = some (.mul f g))
    (hi : ∀ j ∈ f ++ g, j < k) : av T β₀ k = fev T β₀ f * fev T β₀ g := by
  rw [av_spec T β₀ k _ h (by simpa [AD.idx] using hi)]
  rfl

/-! ## Initial state -/

theorem gs_st0 : ∀ w : Fin 108, gs st0 w.val =
    if w.val = 51 ∨ w.val = 52 ∨ w.val = 53 ∨ w.val = 101 ∨ w.val = 106 ∨ w.val = 107 then []
    else [w.val] := by
  decide +kernel

theorem st0_length : st0.length = 108 := by decide +kernel

theorem scratch_cases : ∀ w : Fin 108,
    (w.val = 51 ∨ w.val = 52 ∨ w.val = 53 ∨ w.val = 101 ∨ w.val = 106 ∨ w.val = 107) →
    ∃ j, scratchW j = w := by
  decide +kernel

theorem rel_init (F : ℕ → ℕ) (β₀ : BitAssignment 108) (hv : valid F β₀) : Rel T β₀ st0 β₀ := by
  refine ⟨st0_length, fun w ↦ ?_⟩
  rw [gs_st0]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := scratch_cases w h
    rw [hv.2 j]; rfl
  · rw [fev_single]

/-! ## Records -/

theorem recW_c0W : ∀ i : Fin 23, recW (81 + i.val) = (c0W i).val := by decide +kernel

theorem bit_of_valid (F : ℕ → ℕ) (β₀ : BitAssignment 108) (hv : valid F β₀) (i : Fin 23) :
    β₀ (c0W i) = if (F (regV yW β₀)).testBit i then 1 else 0 := by
  have h := congrArg (fun x ↦ x.testBit i) hv.1
  try simp only at h
  unfold regV at h
  rw [sum_testBit, dif_pos i.isLt, Nat.testBit_mod_two_pow] at h
  simp only [i.isLt, decide_true, Bool.true_and] at h
  unfold regV
  rw [← h]
  exact (ite_decide_eq _).symm

theorem hR_of_valid (F : ℕ → ℕ) (β₀ : BitAssignment 108) (hv : valid F β₀) :
    ∀ v (β : BitAssignment 108), 81 ≤ v → v < 104 →
      (∀ w : Fin 108, w.val < 25 → β w = fev T β₀ [w.val]) → rec F v β = fev T β₀ [recW v] := by
  intro v β h1 h2 hy
  have hry : regV yW β = regV yW β₀ := by
    unfold regV
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hy (yW i) (show i.val < 25 from i.isLt)
    rw [this, fev_single]
  obtain ⟨i, rfl⟩ : ∃ i : Fin 23, v = 81 + i.val := ⟨⟨v - 81, by omega⟩, by simp; omega⟩
  rw [recW_c0W, fev_single, bit_of_valid F β₀ hv, rec, if_pos ⟨h1, h2⟩, hry,
    Nat.add_sub_cancel_left]

/-! ## The run on valid inputs -/

theorem run_valid (F : ℕ → ℕ) (β₀ : BitAssignment 108) (hv : valid F β₀) :
    okL (rec F) cst ps β₀ ∧ Rel T β₀ stF (runL ps β₀) :=
  runC_sound T β₀ (rec F) (hR_of_valid F β₀ hv) codes 109 154 st0 stF β₀ run_codes
    (rel_init F β₀ hv)

end LP1Proof.B1
