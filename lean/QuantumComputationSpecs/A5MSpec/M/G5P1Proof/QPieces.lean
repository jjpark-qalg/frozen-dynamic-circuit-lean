/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Per-piece realizations used by the general chain theorem.

Copies (with the `VI` hypothesis dropped, which the original proofs do not use for these pieces):
`soundNV_circuit` ← `LP1Spec.sound_circuit`, `soundNV_andC` ← `LP1Spec.sound_andC`
(`QuantumComputationSpecs/LP1Spec/Sound.lean`), `realizes_of_soundNV` ←
`LP1Proof.realizesCleanOn_of_soundF'` (`LP1Proof/Helpers.lean`), `qIfCZ_realizes` ←
`LP1Proof.qIfZ_realizes`. New: `ket_czCirc`, `realizes_empty`, `wp_andU_split`, `realizes_of_wp_eq`,
`clean_perm`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Pieces

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5P1Proof

open LP1Spec LP1Proof

variable {n : ℕ}

/-- `SoundF` without the store hypothesis (for pieces that do not touch the store). -/
def SoundNV (P : DynamicCircuit ℕ n) (S : BitAssignment n → Prop)
    (g : Equiv.Perm (BitAssignment n)) : Prop :=
  ∀ Θ : CQAssertion (Store ℕ) (2 ^ n), Supp Θ (fun γ ↦ S (g.symm γ)) →
    Θ.qAssign (gU g) ≤ wp P.compile Θ

theorem soundNV_circuit (c : Circuit n) (S : BitAssignment n → Prop)
    (g : Equiv.Perm (BitAssignment n)) (hc : c.eval = gU g) :
    SoundNV (.circuit c) S g := by
  intro Θ _
  exact le_of_eq (by rw [DynamicCircuit.compile_circuit, DynamicCircuit.wp_circuit_compile, hc])

theorem soundNV_identity (S : BitAssignment n → Prop) :
    SoundNV (DynamicCircuit.identity) S (Equiv.refl _) :=
  soundNV_circuit .identity S _ (by rw [gU_refl, Circuit.eval_identity])

theorem soundNV_andC (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
    (S : BitAssignment n → Prop) (hS : ∀ β, S β → β a = 0) :
    SoundNV (DynamicCircuit.andCompute c₁ c₂ a h₁a h₂a) S (toffPerm c₁ c₂ a) := by
  intro Θ hs
  have hCP : (Circuit.andCompute c₁ c₂ a h₁a h₂a).eval.1 * proj (fun β ↦ β a = 0) =
      (gU (toffPerm c₁ c₂ a)).1 * proj (fun β ↦ β a = 0) := by
    apply matrix_ext_ket
    intro β
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj_ket]
    by_cases hb : β a = 0
    · rw [if_pos hb, gU_ket, andCompute_mulVec_ket_of_zero _ _ _ h₁a h₂a β hb,
        toffPerm_apply_of_ne ⟨h₁₂, h₁a, h₂a⟩, hb, zero_add]
    · rw [if_neg hb, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hAS : proj (fun γ ↦ ((toffPerm c₁ c₂ a).symm γ) a = 0) *
      proj (fun γ ↦ S ((toffPerm c₁ c₂ a).symm γ)) =
      proj (fun γ ↦ S ((toffPerm c₁ c₂ a).symm γ)) :=
    proj_mul_of_imp fun γ hγ ↦ hS _ hγ
  have hkey := andC_key (Circuit.andCompute c₁ c₂ a h₁a h₂a).eval.1 (gU (toffPerm c₁ c₂ a)).1
    (proj (fun β ↦ β a = 0)) _ _
    (congrArg Subtype.val (Unitary.star_mul_self (Circuit.andCompute c₁ c₂ a h₁a h₂a).eval))
    (gU_star_mul _) (gU_mul_star _)
    hCP (gU_proj _ _) hAS
  apply le_of_eq
  simp only [DynamicCircuit.andCompute, DynamicCircuit.compile_circuit,
    DynamicCircuit.wp_circuit_compile]
  apply cq_ext
  intro σ
  rw [CQAssertion.qAssign_apply_mat, CQAssertion.qAssign_apply_mat]
  exact (conj_eq_of_mul_proj _ _ _ _ (hs σ) hkey (proj_conjTranspose _)).symm

/-- Clean realization with **no written variable** from `SoundNV`. -/
theorem realizes_of_soundNV {P : DynamicCircuit ℕ n} {S : BitAssignment n → Prop}
    {g : Equiv.Perm (BitAssignment n)} (h : SoundNV P S g) :
    RealizesCleanOn P S g (fun _ ↦ False) := by
  intro Θ _ hs σ
  rw [withDebt_noDebt']
  have hs' : Supp Θ (fun γ ↦ S (g.symm γ)) := by
    refine supp_mono hs fun γ ⟨β, hβ, hgβ⟩ ↦ ?_
    rw [← hgβ, Equiv.symm_apply_apply]; exact hβ
  have hle := h Θ hs' σ
  have hsuppS : Supp (Θ.qAssign (gU g)) S := by
    have := supp_qAssign g hs'
    refine supp_mono this fun β hβ ↦ ?_
    simpa using hβ
  have heq : (Θ σ).1.conj (signDiag (noDebt σ) * (basisMap S g)ᴴ) =
      ((Θ.qAssign (gU g)) σ).1 := by
    apply HermitianMat.ext
    have hp := hsuppS σ
    rw [CQAssertion.qAssign_apply_mat] at hp
    rw [CQAssertion.qAssign_apply_mat, conj_apply_mat, basisMap_eq_gU_proj']
    rw [show signDiag ((noDebt : Debt ℕ n) σ) = 1 from signDiag_zero', Matrix.one_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, proj_conjTranspose]
    conv_rhs => rw [← hp]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact hle

/-- A clean basis-permuting piece passes any debt. -/
theorem clean_perm {P : DynamicCircuit ℕ n} {S : BitAssignment n → Prop}
    {g : Equiv.Perm (BitAssignment n)} (h : SoundNV P S g) (ψ : Debt ℕ n) :
    RealizesWithDebt P S g (fun _ ↦ False) (fun σ β ↦ ψ σ (g β)) ψ := by
  have h1 := realizesWithDebt_frame (realizes_of_soundNV h) (ψ := ψ) (fun _ _ _ _ hv ↦ hv.elim)
  refine realizesWithDebt_congr_out (realizesWithDebt_congr_in h1 ?_) ?_
  · intro σ β _; simp [noDebt]
  · intro σ γ _; simp [noDebt]

/-! ## Conditional `CZ` -/

theorem ket_czCirc (a c : Wire n) (h : a ≠ c) (β : BitAssignment n) :
    (czCirc a c h).eval.1 *ᵥ ket β = bitSign (β a * β c) • ket β := by
  simp only [czCirc, eval_seq_mulVec, ket_H, ket_CNOT, Matrix.mulVec_smul, Matrix.mulVec_add,
    Function.update_self, Function.update_of_ne h, Function.update_idem, zero_add]
  rw [cz_Combine]
  congr 1
  rcases bit_cases (β c) with hb | hb
  · rw [if_pos hb, ← hb, Function.update_eq_self]
  · rw [if_neg (by rw [hb]; exact one_ne_zero), ← hb, Function.update_eq_self]

theorem eval_czCirc_eq_signDiag (a c : Wire n) (h : a ≠ c) :
    (czCirc a c h).eval.1 = signDiag (fun γ ↦ γ a * γ c) := by
  apply matrix_ext_ket; intro β; rw [ket_czCirc, signDiag_ket']

/-- A store-controlled `CZ` pays the debt `[σ v = 1] · γ a · γ c` (and passes any other debt). -/
theorem qIfCZ_realizes (v : ℕ) (a c : Wire n) (h : a ≠ c) (ψ : Debt ℕ n) :
    RealizesWithDebt
      (.qIf (fun σ ↦ σ v = 1) (.circuit (czCirc a c h)) .identity : DynamicCircuit ℕ n)
      (fun _ ↦ True) id (fun _ ↦ False)
      (fun σ γ ↦ (if σ v = 1 then 1 else 0) * (γ a * γ c) + ψ σ γ) ψ := by
  intro Θ _ _ σ
  have hM : basisMap (fun _ : BitAssignment n ↦ True) id = 1 := by
    classical
    apply matrix_ext_ket; intro β; rw [basisMap_ket', if_pos trivial, Matrix.one_mulVec]; rfl
  rw [hM, Matrix.conjTranspose_one, Matrix.mul_one]
  apply le_of_eq
  apply HermitianMat.ext
  simp only [DynamicCircuit.compile_qIf, wp_qIf, DynamicCircuit.compile_identity]
  by_cases hv : σ v = 1
  · simp only [hv, if_true, one_mul, DynamicCircuit.compile_circuit,
      DynamicCircuit.wp_circuit_compile, CQAssertion.qAssign_apply_mat, withDebt,
      Observable.conj_coe, HermitianMat.conj_apply_mat, eval_czCirc_eq_signDiag, signDiag_add',
      Matrix.conjTranspose_mul, signDiag_conjTranspose', Matrix.mul_assoc]
  · simp only [hv, if_false, zero_mul, zero_add, wp_skip, withDebt, Observable.conj_coe,
      HermitianMat.conj_apply_mat]

/-! ## Empty valid set, `wp` transfer, `andUncompute` split -/

theorem realizes_empty (P : DynamicCircuit ℕ n) {S : BitAssignment n → Prop} (hS : ∀ β, ¬ S β)
    (g : BitAssignment n → BitAssignment n) (wr : ℕ → Prop) (φ ψ : Debt ℕ n) :
    RealizesWithDebt P S g wr φ ψ := by
  intro Θ _ _ σ
  have h0 : basisMap S g = 0 := by
    classical
    funext i j
    simp [basisMap, hS]
  rw [h0, Matrix.conjTranspose_zero, Matrix.mul_zero]
  have hz : (Θ σ).1.conj (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 := by
    apply HermitianMat.ext; simp [HermitianMat.conj_apply_mat]
  rw [hz]
  exact (wp P.compile (withDebt ψ Θ) σ).2.1

theorem realizes_of_wp_eq {P Q : DynamicCircuit ℕ n}
    (hPQ : ∀ Θ, wp P.compile Θ = wp Q.compile Θ) {S : BitAssignment n → Prop}
    {g : BitAssignment n → BitAssignment n} {wr : ℕ → Prop} {φ ψ : Debt ℕ n}
    (h : RealizesWithDebt Q S g wr φ ψ) : RealizesWithDebt P S g wr φ ψ := by
  intro Θ hΘ hs σ
  rw [hPQ]
  exact h Θ hΘ hs σ

/-- `andUncompute` is `hmrDeferred` followed by the store-controlled `CZ` (same `wp`). -/
theorem wp_andU_split (v : ℕ) (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂)
    (Θ : CQAssertion (Store ℕ) (2 ^ n)) :
    wp (DynamicCircuit.andUncompute v c₁ c₂ a h₁₂).compile Θ =
      wp (DynamicCircuit.seq (hmrDeferred v a)
        (.qIf (fun σ ↦ σ v = 1) (.circuit (czCirc c₁ c₂ h₁₂)) .identity)).compile Θ := by
  have hfix : Circuit.andUncomputeFixup c₁ c₂ a h₁₂ =
      Circuit.seq (Circuit.X a) (czCirc c₁ c₂ h₁₂) := rfl
  simp only [DynamicCircuit.andUncompute, hmrDeferred, hfix, DynamicCircuit.compile_seq,
    DynamicCircuit.compile_qIf, DynamicCircuit.compile_circuit, Circuit.compile_seq,
    DynamicCircuit.compile_identity, wp_qSeq, wp_qIf, wp_skip]
  congr 2
  funext σ
  by_cases hv : σ v = 1
  · simp only [hv, if_true, DynamicCircuit.wp_circuit_compile, CQAssertion.qAssign_apply]
  · simp [hv]

end G5P1Proof
