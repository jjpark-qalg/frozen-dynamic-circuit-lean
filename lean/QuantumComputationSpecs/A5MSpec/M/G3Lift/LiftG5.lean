/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of G5'' (closure with a frame condition instead of `hcover`). The proof is the proof of
`realizesCleanSubroutine_of_cleanOn` (`LP1Proof/Debt.lean`) with the two
uses of `hcover` replaced by a three-way case split (target wire, ancilla wire, bystander wire); on
bystanders `hfix` is used.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G3Lift.Defs

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G3Lift

open LP1Spec

theorem realizesCleanSubroutine_of_cleanOn_frame' {n : ℕ} {Var : Type} [DecidableEq Var] {k a : ℕ}
    (rT : QRegister k n) (rA : QRegister a n) (hd : rT.DisjointWires rA)
    (f : Equiv.Perm (Fin (2 ^ k))) (P : DynamicCircuit Var n)
    (g : BitAssignment n → BitAssignment n) (wr : Var → Prop)
    (hfix : ∀ β, (∀ j, β (rA j) = 0) → ∀ x : Wire n, (∀ i, rT i ≠ x) → (∀ j, rA j ≠ x) →
      g β x = β x)
    (hg : ∀ β, (∀ j, β (rA j) = 0) → (∀ j, g β (rA j) = 0) ∧ localIdx rT (g β) = f (localIdx rT β))
    (h : RealizesCleanOn P (fun β ↦ ∀ j, β (rA j) = 0) g wr) :
    RealizesCleanSubroutine rT rA hd (permutationUnitary f) P.compile := by
  classical
  have hsk : ∀ (f : BitAssignment n → ZMod 2) (β : BitAssignment n),
      signDiag f *ᵥ ket β = bitSign (f β) • ket β := by
    intro f β
    funext x
    simp only [signDiag, Matrix.mulVec_diagonal, ket, basisState, Pi.single_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hx : x = (basisBits n).symm β
    · subst hx; simp
    · simp [hx]
  have hsh : ∀ f : BitAssignment n → ZMod 2, (signDiag f)ᴴ = signDiag f := by
    intro f
    rw [signDiag, Matrix.diagonal_conjTranspose]
    congr 1; funext i
    rcases bit_cases (f (basisBits n i)) with hb | hb <;> simp [hb, bitSign]
  have hbk : ∀ (T : BitAssignment n → Prop) (q : BitAssignment n → BitAssignment n)
      (β : BitAssignment n), basisMap T q *ᵥ ket β = if T β then ket (q β) else 0 := by
    intro T q β
    rw [ket, basisState, Matrix.mulVec_single_one]
    funext i
    show basisMap T q i ((basisBits n).symm β) = _
    simp only [basisMap, Equiv.apply_symm_apply]
    by_cases hT : T β
    · simp only [hT, true_and, if_true, ket, basisState, Pi.single_apply]
      by_cases hi : i = (basisBits n).symm (q β)
      · subst hi; simp
      · have : q β ≠ basisBits n i := fun e ↦ hi (by rw [e, Equiv.symm_apply_apply])
        simp [hi, this]
    · simp [hT]
  have hsadd : ∀ a b : BitAssignment n → ZMod 2,
      signDiag (fun β ↦ a β + b β) = signDiag a * signDiag b := by
    intro a b
    simp only [signDiag, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rcases bit_cases (a (basisBits n i)) with h1 | h1 <;>
      rcases bit_cases (b (basisBits n i)) with h2 | h2 <;>
      simp [h1, h2, bitSign, one_add_one_zmod2]
  have hD0 : ∀ σ : Store Var, signDiag ((noDebt : Debt Var n) σ) = 1 := by
    intro σ
    rw [signDiag, ← Matrix.diagonal_one]
    congr 1 <;> funext i <;> simp [noDebt, bitSign]
  have hproj_le : ∀ T : BitAssignment n → Prop, proj T ≤ 1 := by
    intro T
    rw [Matrix.le_iff, proj, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i
    split_ifs <;> simp
  have hMH : ∀ (T : BitAssignment n → Prop) (q : BitAssignment n → BitAssignment n)
      (γ : BitAssignment n) (i : Fin (2 ^ n)),
      ((basisMap T q)ᴴ *ᵥ ket γ) i = if T (basisBits n i) ∧ q (basisBits n i) = γ then 1 else 0 := by
    intro T q γ i
    rw [ket, basisState, Matrix.mulVec_single_one]
    show star (basisMap T q ((basisBits n).symm γ) i) = _
    simp only [basisMap, Equiv.apply_symm_apply]
    split_ifs <;> simp
  intro M
  apply Triple.of_le_wp
  have hwd : ∀ Θ : CQAssertion (Store Var) (2 ^ n), withDebt noDebt Θ = Θ := by
    intro Θ; apply cq_ext; intro σ
    simp only [withDebt, Observable.conj_coe, HermitianMat.conj_apply_mat, hD0, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
  have hClean : Clean rA = (fun β ↦ ∀ j, β (rA j) = 0) := rfl
  let hf : BitAssignment n → BitAssignment n :=
    fun β ↦ writeReg β rT (basisBits k (f (localIdx rT β)))
  have hnot : ∀ j, rA j ∉ Set.range rT.wires := fun j ↦ Set.disjoint_right.mp hd ⟨j, rfl⟩
  have hA : ∀ β j, hf β (rA j) = β (rA j) := fun β j ↦ writeReg_apply_of_not_mem _ _ _ _ (hnot j)
  have hT : ∀ β i, hf β (rT i) = basisBits k (f (localIdx rT β)) i := fun β i ↦
    writeReg_apply_reg _ _ _ _
  have hloc : ∀ γ : BitAssignment n, basisBits k (localIdx rT γ) = fun i ↦ γ (rT i) := by
    intro γ; simp [localIdx]
  have hB : ∀ β (x : Wire n), (∀ i, rT i ≠ x) → hf β x = β x := fun β x h1 ↦
    writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, e⟩; exact h1 i e)
  have cover3 : ∀ x : Wire n, (∃ i, rT i = x) ∨ (∃ j, rA j = x) ∨
      ((∀ i, rT i ≠ x) ∧ (∀ j, rA j ≠ x)) := by
    intro x
    by_cases h1 : ∃ i, rT i = x
    · exact Or.inl h1
    · by_cases h2 : ∃ j, rA j = x
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨fun i e ↦ h1 ⟨i, e⟩, fun j e ↦ h2 ⟨j, e⟩⟩)
  have hgh : ∀ β, (∀ j, β (rA j) = 0) → g β = hf β := by
    intro β hβ
    funext w
    rcases cover3 w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨h1, h2⟩
    · rw [hT, ← (hg β hβ).2, hloc]
    · rw [hA, (hg β hβ).1 j, hβ j]
    · rw [hfix β hβ w h1 h2, hB β w h1]
  have hcl : ∀ β, (∀ j, β (rA j) = 0) → ∀ j, hf β (rA j) = 0 := fun β hβ j ↦ by rw [hA, hβ j]
  have hU : ∀ β, (rT.embedUnitary (permutationUnitary f)).1 *ᵥ ket β = ket (hf β) := by
    intro β
    rw [QRegister.embedUnitary_val]
    change rT.embedMatrix ((f⁻¹).permMatrix ℂ) *ᵥ ket β = _
    rw [embedMatrix_permMatrix_mulVec_ket]
    rfl
  have hsurj : ∀ γ, (∀ j, γ (rA j) = 0) → imageOn (fun β ↦ ∀ j, β (rA j) = 0) g γ := by
    intro γ hγ
    let β := writeReg γ rT (basisBits k (f.symm (localIdx rT γ)))
    have hβA : ∀ j, β (rA j) = 0 := fun j ↦ by
      rw [show β (rA j) = γ (rA j) from writeReg_apply_of_not_mem _ _ _ _ (hnot j), hγ j]
    refine ⟨β, hβA, ?_⟩
    rw [hgh β hβA]
    have hlβ : localIdx rT β = f.symm (localIdx rT γ) := by
      simp only [localIdx, β, writeReg_apply_reg]
      simp
    funext w
    rcases cover3 w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨h1, h2⟩
    · rw [hT, hlβ, Equiv.apply_symm_apply, hloc]
    · rw [hA, hβA j, hγ j]
    · rw [hB β w h1]
      exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, e⟩; exact h1 i e)
  have hPP : proj (fun β ↦ ∀ j, β (rA j) = 0) * proj (fun β ↦ ∀ j, β (rA j) = 0) =
      proj (fun β ↦ ∀ j, β (rA j) = 0) := proj_mul_of_imp fun _ h ↦ h
  have hsupp : Supp (CQAssertion.restrictToZeroAncilla (fun (_ : Store Var) ↦ M) rA)
      (imageOn (fun β ↦ ∀ j, β (rA j) = 0) g) := by
    refine supp_mono (S := fun β ↦ ∀ j, β (rA j) = 0) ?_ (fun γ hγ ↦ hsurj γ hγ)
    intro σ
    rw [CQAssertion.restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat, ancProj_eq, hClean,
      proj_conjTranspose]
    calc proj (fun β ↦ ∀ j, β (rA j) = 0) * (proj (fun β ↦ ∀ j, β (rA j) = 0) * M.1.mat *
          proj (fun β ↦ ∀ j, β (rA j) = 0)) * proj (fun β ↦ ∀ j, β (rA j) = 0)
        = (proj (fun β ↦ ∀ j, β (rA j) = 0) * proj (fun β ↦ ∀ j, β (rA j) = 0)) * M.1.mat *
            (proj (fun β ↦ ∀ j, β (rA j) = 0) * proj (fun β ↦ ∀ j, β (rA j) = 0)) := by
          simp only [Matrix.mul_assoc]
      _ = proj (fun β ↦ ∀ j, β (rA j) = 0) * M.1.mat * proj (fun β ↦ ∀ j, β (rA j) = 0) := by
          rw [hPP]
  have hle := h (CQAssertion.restrictToZeroAncilla (fun (_ : Store Var) ↦ M) rA)
    (fun _ _ _ _ ↦ rfl) hsupp
  rw [hwd] at hle
  have hPG : proj (fun β ↦ ∀ j, β (rA j) = 0) * basisMap (fun β ↦ ∀ j, β (rA j) = 0) g =
      (rT.embedUnitary (permutationUnitary f)).1 * proj (fun β ↦ ∀ j, β (rA j) = 0) := by
    apply matrix_ext_ket; intro β
    by_cases hβ : ∀ j, β (rA j) = 0
    · simp only [← Matrix.mulVec_mulVec, proj_ket, hbk, if_pos hβ, hU, hgh β hβ,
        if_pos (hcl β hβ)]
    · simp only [← Matrix.mulVec_mulVec, proj_ket, hbk, if_neg hβ, Matrix.mulVec_zero]
  have hPHP : proj (fun β ↦ ∀ j, β (rA j) = 0) * (rT.embedUnitary (permutationUnitary f)).1 *
      proj (fun β ↦ ∀ j, β (rA j) = 0) =
      (rT.embedUnitary (permutationUnitary f)).1 * proj (fun β ↦ ∀ j, β (rA j) = 0) := by
    apply matrix_ext_ket; intro β
    by_cases hβ : ∀ j, β (rA j) = 0
    · simp only [← Matrix.mulVec_mulVec, proj_ket, if_pos hβ, hU, if_pos (hcl β hβ)]
    · simp only [← Matrix.mulVec_mulVec, proj_ket, if_neg hβ, Matrix.mulVec_zero]
  intro σ
  change _ ≤ (wp P.compile (CQAssertion.restrictToZeroAncilla (fun (_ : Store Var) ↦ M) rA) σ).1
  refine Eq.trans_le ?_ (hle σ)
  apply HermitianMat.ext
  simp only [CQAssertion.restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat,
    CQAssertion.qAssign_apply_mat, ancProj_eq, hClean, proj_conjTranspose, hD0, Matrix.one_mul,
    Matrix.conjTranspose_conjTranspose]
  exact final_alg _ _ _ _ (proj_conjTranspose _) hPG hPHP

end G3Lift
