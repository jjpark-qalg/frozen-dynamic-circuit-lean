/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Judgments for the single translated instructions, among them the deferred measurement
(`hmrDeferred_realizesWithDebt`).

`conj_add_conj_eq'` is a copy of a `private` lemma of `QuantumComputation/Circuits/Toffoli.lean` in
google-deepmind/formal-quantum-computation (commit 489edc7), Copyright 2026 Google LLC, Apache License 2.0;
only its name was changed.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Helpers
public import QuantumComputationSpecs.A5MSpec.M.LP1Spec.Kmb

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof

open LP1Spec

variable {n : ℕ}

/-- Copy (see header) of the library's private `conj_add_conj_eq`. -/
theorem conj_add_conj_eq' (A : HermitianMat (Fin (2 ^ n)) ℂ)
    (B₀ B₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    A.conj B₀ᴴ + A.conj B₁ᴴ =
      A.conj (sqrtHalf • (B₀ + B₁))ᴴ + A.conj (sqrtHalf • (B₀ - B₁))ᴴ := by
  ext1
  simp only [HermitianMat.mat_add, conj_apply_mat, conjTranspose_conjTranspose,
    conjTranspose_smul, star_sqrtHalf, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_add,
    conjTranspose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  match_scalars <;> first | ring1 | linear_combination (-2 : ℂ) * sqrtHalf_mul_sqrtHalf

/-- Weakest precondition of the deferred measurement `hmrDeferred v a`. -/
theorem wp_hmrDeferred_apply (v : ℕ) (a : Wire n) (Θ : CQAssertion (Store ℕ) (2 ^ n))
    (σ : Store ℕ) :
    let P₀ := (QRegister.singleton a).basisOutcomeProjector 0
    let P₁ := (QRegister.singleton a).basisOutcomeProjector 1
    (wp (hmrDeferred v a).compile Θ σ).1 =
      (Θ (Function.update σ v 0)).1.conj (P₀ * (Circuit.H a).eval.1)ᴴ +
      (Θ (Function.update σ v 1)).1.conj
        ((Circuit.X a).eval.1 * P₁ * (Circuit.H a).eval.1)ᴴ := by
  intro P₀ P₁
  have hmeas_apply :
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton a))
          (.qIf (fun σ'' ↦ σ'' v = 1)
            (DynamicCircuit.circuit (Circuit.X a)).compile
            (DynamicCircuit.identity : DynamicCircuit ℕ n).compile)) Θ σ).1 =
        (Θ (Function.update σ v 0)).1.conj P₀ᴴ +
          ((Θ (Function.update σ v 1)).1.conj (Circuit.X a).eval.1ᴴ).conj P₁ᴴ := by
    have hsubst0 : σ.subst v 0 = Function.update σ v 0 := by
      funext y; simp [Store.subst, Function.update]
    have hsubst1 : σ.subst v 1 = Function.update σ v 1 := by
      funext y; simp [Store.subst, Function.update]
    simp only [wp, QProg.measureRegister, CQAssertion.qMeasure_coe]
    change ∑ o : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    simp [hsubst0, hsubst1, DynamicCircuit.wp_circuit_compile,
      Matrix.star_eq_conjTranspose, QRegister.computationalBasisMeasurement_apply, P₀, P₁]
  change (wp (Circuit.H a).compile
      (wp (.qSeq (QProg.measureRegister v (QRegister.singleton a))
        (.qIf (fun σ'' ↦ σ'' v = 1)
          (DynamicCircuit.circuit (Circuit.X a)).compile
          (DynamicCircuit.identity : DynamicCircuit ℕ n).compile)) Θ) σ).1 = _
  rw [DynamicCircuit.wp_circuit_compile]
  simp only [CQAssertion.qAssign_apply, Observable.conj_coe, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]
  rw [hmeas_apply, map_add, conj_conj, conj_conj, conj_conj]
  simp only [Matrix.mul_assoc, conjTranspose_mul]

/-- The debt of one deferred measurement of a wire holding `f β`: `(-1)^(m · f)`, with the record
bit `m = [σ v = 1]` (the reading of `qIf (fun σ ↦ σ v = 1)`). -/
def hmrDebt (v : ℕ) (f : BitAssignment n → ZMod 2) : Debt ℕ n :=
  fun σ γ ↦ (if σ v = 1 then 1 else 0) * f γ

theorem bitSign_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  rcases bit_cases x with hx | hx <;> rcases bit_cases y with hy | hy <;>
    simp [hx, hy, bitSign, one_add_one_zmod2]

/-- **Non-vacuity, positive example.** A deferred X-basis measurement into `v` of a wire `a`
holding `f β` (`f` independent of `a`) realizes "reset `a`" on the states with `a = f`, writing
only `v`, with the outgoing debt `(-1)^(m · f)`. -/
theorem hmrDeferred_realizesWithDebt (v : ℕ) (a : Wire n) (f : BitAssignment n → ZMod 2)
    (hf : ∀ β x, f (Function.update β a x) = f β) :
    RealizesWithDebt (hmrDeferred v a) (fun β ↦ β a = f β) (fun β ↦ Function.update β a 0)
      (fun w ↦ w = v) noDebt (hmrDebt v f) := by
  intro Θ hΘ _ σ
  have hD₀ : signDiag (hmrDebt v f (Function.update σ v 0)) = 1 := by
    have : hmrDebt v f (Function.update σ v 0) = fun _ ↦ 0 := by
      funext γ; simp [hmrDebt]
    rw [this, signDiag_zero']
  have hD₁h : (signDiag (hmrDebt v f (Function.update σ v 1)))ᴴ =
      signDiag (hmrDebt v f (Function.update σ v 1)) := by
    rw [signDiag, Matrix.diagonal_conjTranspose]
    congr 1; funext i
    rcases bit_cases (hmrDebt v f (Function.update σ v 1) (basisBits n i)) with h | h <;>
      simp [h, bitSign]
  have e0 : (withDebt (hmrDebt v f) Θ (Function.update σ v 0)).1 = (Θ σ).1 := by
    rw [withDebt, Observable.conj_coe, hΘ σ v 0 rfl, hD₀]
    ext1; simp [conj_apply_mat]
  have e1 : (withDebt (hmrDebt v f) Θ (Function.update σ v 1)).1 =
      (Θ σ).1.conj (signDiag (hmrDebt v f (Function.update σ v 1))) := by
    rw [withDebt, Observable.conj_coe, hΘ σ v 1 rfl]
  have hrhs : (wp (hmrDeferred v a).compile (withDebt (hmrDebt v f) Θ) σ).1 =
      (Θ σ).1.conj ((QRegister.singleton a).basisOutcomeProjector 0 * (Circuit.H a).eval.1)ᴴ +
      (Θ σ).1.conj (signDiag (hmrDebt v f (Function.update σ v 1)) *
        ((Circuit.X a).eval.1 * (QRegister.singleton a).basisOutcomeProjector 1 *
          (Circuit.H a).eval.1))ᴴ := by
    rw [wp_hmrDeferred_apply, e0, e1, conj_conj, Matrix.conjTranspose_mul (signDiag _), hD₁h]
  have hkey : sqrtHalf • ((QRegister.singleton a).basisOutcomeProjector 0 * (Circuit.H a).eval.1 +
      signDiag (hmrDebt v f (Function.update σ v 1)) *
        ((Circuit.X a).eval.1 * (QRegister.singleton a).basisOutcomeProjector 1 *
          (Circuit.H a).eval.1)) =
      basisMap (fun β ↦ β a = f β) (fun β ↦ Function.update β a 0) := by
    classical
    apply matrix_ext_ket
    intro β
    rw [basisMap_ket', Matrix.smul_mulVec, Matrix.add_mulVec]
    simp only [← Matrix.mulVec_mulVec, ket_H, Matrix.mulVec_smul, Matrix.mulVec_add,
      ket_projector_zero, ket_projector_one, Function.update_self, ↓reduceIte, one_ne_zero,
      zero_ne_one, Matrix.mulVec_zero, smul_zero, add_zero, zero_add, ket_X, Function.update_idem,
      one_add_one_zmod2, signDiag_ket', hmrDebt, hf]
    rw [one_mul]
    rcases bit_cases (β a) with ha | ha <;> rcases bit_cases (f β) with hfb | hfb <;>
      simp only [ha, hfb, bitSign, ↓reduceIte, one_ne_zero, smul_smul, ← add_smul, zero_ne_one,
        one_smul, neg_smul, mul_one, mul_neg, add_neg_cancel, zero_smul, if_true, if_false]
    all_goals
      try simp only [neg_neg, smul_neg, add_neg_cancel, smul_zero, ← add_smul, smul_smul]
    all_goals
      rw [show sqrtHalf * (sqrtHalf + sqrtHalf) = 1 by
        linear_combination 2 * sqrtHalf_mul_sqrtHalf, one_smul]
  rw [hrhs, conj_add_conj_eq' (Θ σ).1, hkey,
    show signDiag ((noDebt : Debt ℕ n) σ) = 1 from signDiag_zero', Matrix.one_mul]
  exact le_add_of_nonneg_right ((Θ σ).1.conj_nonneg' _ (Θ σ).2.1)


/-! ## Per-piece judgments with a passing debt `ψ` (new) -/

/-- A basis-permuting circuit transports any debt that ignores `v`. -/
theorem circuit_debt (v : ℕ) (c : Circuit n) (S : BitAssignment n → Prop)
    (p : Equiv.Perm (BitAssignment n)) (hc : c.eval = gU p) (ψ : Debt ℕ n)
    (hψ : DebtIgnores (fun w ↦ w = v) ψ) :
    RealizesWithDebt (.circuit c) S p (fun w ↦ w = v) (fun σ β ↦ ψ σ (p β)) ψ := by
  have h := realizesWithDebt_frame (realizesCleanOn_of_soundF' (sound_circuit v c S p hc)) hψ
  refine realizesWithDebt_congr_out (realizesWithDebt_congr_in h ?_) ?_
  · intro σ β _; simp [noDebt]
  · intro σ γ _; simp [noDebt]

/-- Temporary-AND compute (4 T) on a clean target, with a passing debt. -/
theorem andC_debt (v : ℕ) (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
    (S : BitAssignment n → Prop) (hS : ∀ β, S β → β a = 0) (ψ : Debt ℕ n)
    (hψ : DebtIgnores (fun w ↦ w = v) ψ) :
    RealizesWithDebt (DynamicCircuit.andCompute c₁ c₂ a h₁a h₂a) S (toffPerm c₁ c₂ a)
      (fun w ↦ w = v) (fun σ β ↦ ψ σ (toffPerm c₁ c₂ a β)) ψ := by
  have h := realizesWithDebt_frame
    (realizesCleanOn_of_soundF' (sound_andC v c₁ c₂ a h₁₂ h₁a h₂a S hS)) hψ
  refine realizesWithDebt_congr_out (realizesWithDebt_congr_in h ?_) ?_
  · intro σ β _; simp [noDebt]
  · intro σ γ _; simp [noDebt]

/-- Measurement-based AND erase (0 T, outcome in `v`, corrected in place), with a passing debt. -/
theorem andU_debt (v : ℕ) (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
    (S : BitAssignment n → Prop) (hS : ∀ β, S β → β a = β c₁ * β c₂) (ψ : Debt ℕ n)
    (hψ : DebtIgnores (fun w ↦ w = v) ψ) :
    RealizesWithDebt (DynamicCircuit.andUncompute v c₁ c₂ a h₁₂) S (toffPerm c₁ c₂ a)
      (fun w ↦ w = v) (fun σ β ↦ ψ σ (toffPerm c₁ c₂ a β)) ψ := by
  have h := realizesWithDebt_frame
    (realizesCleanOn_of_soundF' (sound_andU v c₁ c₂ a h₁₂ h₁a h₂a S hS)) hψ
  refine realizesWithDebt_congr_out (realizesWithDebt_congr_in h ?_) ?_
  · intro σ β _; simp [noDebt]
  · intro σ γ _; simp [noDebt]

/-- Deferred X-basis measurement of a wire holding `f β`, adding its debt to a passing debt. -/
theorem hmr_debt (v : ℕ) (a : Wire n) (f : BitAssignment n → ZMod 2)
    (hf : ∀ β x, f (Function.update β a x) = f β) (ψ : Debt ℕ n)
    (hψ : DebtIgnores (fun w ↦ w = v) ψ) :
    RealizesWithDebt (hmrDeferred v a) (fun β ↦ β a = f β) (fun β ↦ Function.update β a 0)
      (fun w ↦ w = v) (fun σ β ↦ ψ σ (Function.update β a 0))
      (fun σ γ ↦ hmrDebt v f σ γ + ψ σ γ) := by
  have h := realizesWithDebt_frame (hmrDeferred_realizesWithDebt v a f hf) hψ
  refine realizesWithDebt_congr_in h ?_
  intro σ β _; simp [noDebt]

/-- Restricting the valid inputs keeps a judgment, when the basis map is injective on them. -/
theorem realizesWithDebt_restrict {Var : Type} [DecidableEq Var] {P : DynamicCircuit Var n}
    {S S' : BitAssignment n → Prop} {g : BitAssignment n → BitAssignment n} {wr : Var → Prop}
    {φin φout : Debt Var n} (h : RealizesWithDebt P S g wr φin φout) (hSS : ∀ β, S' β → S β)
    (hinj : ∀ β β', S β → S β' → g β = g β' → β = β') :
    RealizesWithDebt P S' g wr φin φout := by
  classical
  intro Θ hΘ hs σ
  have hs₀ : Supp Θ (imageOn S g) := supp_mono hs fun γ ⟨β, hβ, he⟩ ↦ ⟨β, hSS β hβ, he⟩
  refine Eq.trans_le ?_ (h Θ hΘ hs₀ σ)
  have hM : proj (imageOn S' g) * basisMap S g = basisMap S' g := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, basisMap_ket', basisMap_ket']
    by_cases hb : S' β
    · rw [if_pos (hSS β hb), if_pos hb, proj_ket, if_pos ⟨β, hb, rfl⟩]
    · rw [if_neg hb]
      by_cases hb' : S β
      · rw [if_pos hb', proj_ket, if_neg]
        rintro ⟨β', hβ', he⟩
        exact hb (hinj β' β (hSS β' hβ') hb' he ▸ hβ')
      · rw [if_neg hb', Matrix.mulVec_zero]
  apply HermitianMat.ext
  simp only [HermitianMat.conj_apply_mat]
  rw [← hM]
  simp only [Matrix.conjTranspose_mul, proj_conjTranspose, Matrix.mul_assoc]
  conv_rhs => rw [← hs σ]
  simp only [Matrix.mul_assoc]

end LP1Proof
