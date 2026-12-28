/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Refutations 1 and 2 of the paper: `not_chain_gen` and `not_walk_load` prove the negations of the
statements `chain_gen` and `walk_load_realizes`.

The counterexample is the list `X w0 ; HMR wa 1 ; X w0` with `rec = β w0 * β w2` and the inputs
`β wa = (β w0 + 1) * β w2`.  The two readings of the debt differ by `β w2`, a relative sign.
The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` only (printed below).
-/
import QuantumComputationSpecs.A5MExtra.M.G5WalkSpec.Blocks

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace BVSem2
open LP1Spec LP1Proof G5WalkSpec

theorem proj_le_one' {n : ℕ} (S : BitAssignment n → Prop) :
    proj S ≤ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  rw [Matrix.le_iff]
  have : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - proj S =
      Matrix.diagonal (fun i ↦ (1 : ℂ) - if S (basisBits n i) then 1 else 0) := by
    rw [proj, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro i
  split_ifs <;> simp

theorem qf_mat {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) :
    star x ⬝ᵥ (B * A * Bᴴ) *ᵥ x = star (Bᴴ *ᵥ x) ⬝ᵥ A *ᵥ (Bᴴ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

theorem qf_conj {m : ℕ} (A : HermitianMat (Fin m) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m → ℂ) :
    star x ⬝ᵥ (A.conj B).mat *ᵥ x = star (Bᴴ *ᵥ x) ⬝ᵥ A.mat *ᵥ (Bᴴ *ᵥ x) := by
  rw [HermitianMat.conj_apply_mat, qf_mat]

theorem qf_unit {m : ℕ} (A U : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) :
    star x ⬝ᵥ (Uᴴ * A * U) *ᵥ x = star (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) := by
  have := qf_mat A Uᴴ x
  rwa [Matrix.conjTranspose_conjTranspose] at this

theorem qf_single {m : ℕ} (e : Fin m) (w : Fin m → ℂ) :
    star w ⬝ᵥ (Matrix.single e e (1 : ℂ)) *ᵥ w = star (w e) * w e := by
  rw [Matrix.single_mulVec]
  show star w ⬝ᵥ Pi.single e (1 * w e) = _
  rw [dotProduct_single, one_mul]
  rfl


abbrev NN : ℕ := G5WalkSpec.Blocks.N
abbrev w0 : Wire NN := 0
abbrev wa : Wire NN := 1
abbrev w2 : Wire NN := 2

noncomputable def xP : Pc NN := Pc.perm (Circuit.X w0) (xPerm w0) (eval_X w0)
noncomputable def psE : List (Pc NN) := [xP, Pc.hmr 1 wa, xP]
def recE : ℕ → BitAssignment NN → ZMod 2 := fun _ β ↦ β w0 * β w2
def cstE : ℕ → ZMod 2 := fun _ ↦ 0
def WE : ℕ → Prop := fun u ↦ u = 0 ∨ u = 1
def SE : BitAssignment NN → Prop := fun β ↦ β wa = (β w0 + 1) * β w2

theorem runE (β : BitAssignment NN) : runL psE β = Function.update β wa 0 := by
  funext i
  simp only [psE, runL, xP, Pc.map, Function.comp_apply, id_eq, xPerm_apply]
  by_cases h0 : i = w0
  · subst h0
    simp [Function.update_apply, z2_aa]
  · by_cases h1 : i = wa
    · subst h1; simp [Function.update_apply]
    · simp [Function.update_apply, h0, h1]

theorem freshE : Chain.FreshL recE psE := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro v a h; simp [xP] at h
  · intro v a h
    simp only [Pc.hmr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by decide, ?_, ?_⟩
    · intro a' h'; simp [xP] at h'
    · intro w β x; have h21 : w2 ≠ wa := by decide
      have h01 : w0 ≠ wa := by decide
      simp [recE, Function.update_apply, h21, h01]
  · intro v a h; simp [xP] at h

theorem hcompE : ∀ w β, recE w (runL psE β) = recE w β := by
  intro w β; rw [runE]
  have h21 : w2 ≠ wa := by decide
  have h01 : w0 ≠ wa := by decide
  simp [recE, Function.update_apply, h21, h01]

theorem hWE : ∀ v a, Pc.hmr v a ∈ psE → WE v := by
  intro v a h
  simp [psE, xP] at h
  exact Or.inr h.1

theorem hSE : ∀ β, SE β → okL recE cstE psE β := by
  intro β hβ
  refine ⟨trivial, ?_, trivial, trivial⟩
  show (xPerm w0 β) wa = recE 1 (xPerm w0 β) + cstE 1
  simp [recE, cstE, Function.update_apply]
  exact hβ


def z0 : BitAssignment NN := fun _ ↦ 0
def e1 : BitAssignment NN := Function.update z0 w0 1
def e2 : BitAssignment NN := Function.update e1 w2 1
def f2 : BitAssignment NN := Function.update z0 w2 1
def za : BitAssignment NN := Function.update z0 wa 1
def f2a : BitAssignment NN := Function.update f2 wa 1

theorem kX_e1 : (Circuit.X w0).eval.1 *ᵥ ket e1 = ket z0 := by rw [ket_X]; congr 1 <;> decide
theorem kX_e2 : (Circuit.X w0).eval.1 *ᵥ ket e2 = ket f2 := by rw [ket_X]; congr 1 <;> decide
theorem kX_z0 : (Circuit.X w0).eval.1 *ᵥ ket z0 = ket e1 := by rw [ket_X]; congr 1 <;> decide
theorem kX_f2 : (Circuit.X w0).eval.1 *ᵥ ket f2 = ket e2 := by rw [ket_X]; congr 1 <;> decide
theorem kXa_za : (Circuit.X wa).eval.1 *ᵥ ket za = ket z0 := by rw [ket_X]; congr 1 <;> decide
theorem kXa_f2a : (Circuit.X wa).eval.1 *ᵥ ket f2a = ket f2 := by rw [ket_X]; congr 1 <;> decide
theorem kH_z0 : (Circuit.H wa).eval.1 *ᵥ ket z0 = sqrtHalf • (ket z0 + ket za) := by
  rw [ket_H, show Function.update z0 wa 0 = z0 by decide, show z0 wa = 0 by decide]
  simp [bitSign, za]
theorem kH_f2 : (Circuit.H wa).eval.1 *ᵥ ket f2 = sqrtHalf • (ket f2 + ket f2a) := by
  rw [ket_H, show Function.update f2 wa 0 = f2 by decide, show f2 wa = 0 by decide]
  simp [bitSign, f2a]
theorem kH2_e1 : (Circuit.H w2).eval.1 *ᵥ ket e1 = sqrtHalf • (ket e1 + ket e2) := by
  rw [ket_H, show Function.update e1 w2 0 = e1 by decide, show e1 w2 = 0 by decide]
  simp [bitSign, e2]
theorem kH2_e2 : (Circuit.H w2).eval.1 *ᵥ ket e2 = sqrtHalf • (ket e1 + (-1 : ℂ) • ket e2) := by
  rw [ket_H, show Function.update e2 w2 0 = e1 by decide, show e2 w2 = 1 by decide,
    show Function.update e2 w2 1 = e2 by decide]
  simp [bitSign]
theorem kP0_z0 : (QRegister.singleton wa).basisOutcomeProjector 0 *ᵥ ket z0 = ket z0 := by
  rw [ket_projector_zero, if_pos (by decide)]
theorem kP0_za : (QRegister.singleton wa).basisOutcomeProjector 0 *ᵥ ket za = 0 := by
  rw [ket_projector_zero, if_neg (by decide)]
theorem kP0_f2 : (QRegister.singleton wa).basisOutcomeProjector 0 *ᵥ ket f2 = ket f2 := by
  rw [ket_projector_zero, if_pos (by decide)]
theorem kP0_f2a : (QRegister.singleton wa).basisOutcomeProjector 0 *ᵥ ket f2a = 0 := by
  rw [ket_projector_zero, if_neg (by decide)]
theorem kP1_z0 : (QRegister.singleton wa).basisOutcomeProjector 1 *ᵥ ket z0 = 0 := by
  rw [ket_projector_one, if_neg (by decide)]
theorem kP1_za : (QRegister.singleton wa).basisOutcomeProjector 1 *ᵥ ket za = ket za := by
  rw [ket_projector_one, if_pos (by decide)]
theorem kP1_f2 : (QRegister.singleton wa).basisOutcomeProjector 1 *ᵥ ket f2 = 0 := by
  rw [ket_projector_one, if_neg (by decide)]
theorem kP1_f2a : (QRegister.singleton wa).basisOutcomeProjector 1 *ᵥ ket f2a = ket f2a := by
  rw [ket_projector_one, if_pos (by decide)]
theorem ket_e1_ie : ket e1 ((basisBits NN).symm e1) = 1 := by simp [ket, basisState]
theorem ket_e2_ie : ket e2 ((basisBits NN).symm e1) = 0 := by
  have : e1 ≠ e2 := by decide
  simp [ket, basisState, Pi.single_apply, this]
theorem SE_e1 : SE e1 := by unfold SE; decide
theorem SE_e2 : SE e2 := by unfold SE; decide
theorem run_e1 : runL psE e1 = e1 := by rw [runE]; decide
theorem run_e2 : runL psE e2 = e2 := by rw [runE]; decide
theorem sgn_e1 : bitSign (e1 w0 * e1 w2) = 1 := by
  rw [show e1 w0 * e1 w2 = 0 by decide]; simp [bitSign]
theorem sgn_e2 : bitSign (e2 w0 * e2 w2) = -1 := by
  rw [show e2 w0 * e2 w2 = 1 by decide]; simp [bitSign]


theorem I_e1 : imageOn SE (runL psE) e1 := ⟨e1, SE_e1, run_e1⟩
theorem I_e2 : imageOn SE (runL psE) e2 := ⟨e2, SE_e2, run_e2⟩

theorem vL_val :
    (((Circuit.H w2).eval.1 * proj (imageOn SE (runL psE))) *ᵥ
      ((1 * (basisMap SE (runL psE))ᴴ)ᴴ *ᵥ (ket e1 + ket e2))) ((basisBits NN).symm e1)
      = 2 * sqrtHalf := by
  classical
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, basisMap_ket',
    if_pos SE_e1, if_pos SE_e2, run_e1, run_e2, proj_ket, if_pos I_e1, if_pos I_e2, kH2_e1, kH2_e2,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_e1_ie, ket_e2_ie]
  ring

theorem v0_val :
    (((Circuit.H w2).eval.1 * proj (imageOn SE (runL psE))) *ᵥ
      ((signDiag fun _ ↦ (0 : ZMod 2))ᴴ *ᵥ (Circuit.X w0).eval.1 *ᵥ
        ((QRegister.singleton wa).basisOutcomeProjector 0 * (Circuit.H wa).eval.1) *ᵥ
          (Circuit.X w0).eval.1 *ᵥ (ket e1 + ket e2))) ((basisBits NN).symm e1) = 1 := by
  classical
  simp only [signDiag_zero', Matrix.conjTranspose_one, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, kX_e1, kX_e2, kH_z0, kH_f2,
    kP0_z0, kP0_za, kP0_f2, kP0_f2a, add_zero, kX_z0, kX_f2, proj_ket, if_pos I_e1, if_pos I_e2,
    kH2_e1, kH2_e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_e1_ie, ket_e2_ie]
  have := sqrtHalf_mul_sqrtHalf
  linear_combination 2 * this

theorem v1_val :
    (((Circuit.H w2).eval.1 * proj (imageOn SE (runL psE))) *ᵥ
      ((signDiag fun γ : BitAssignment NN ↦ γ w0 * γ w2)ᴴ *ᵥ (Circuit.X w0).eval.1 *ᵥ
        ((Circuit.X wa).eval.1 * (QRegister.singleton wa).basisOutcomeProjector 1 *
          (Circuit.H wa).eval.1) *ᵥ
          (Circuit.X w0).eval.1 *ᵥ (ket e1 + ket e2))) ((basisBits NN).symm e1) = 0 := by
  classical
  simp only [signDiag_conjTranspose', ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, kX_e1, kX_e2, kH_z0, kH_f2,
    kP1_z0, kP1_za, kP1_f2, kP1_f2a, zero_add, kXa_za, kXa_f2a, kX_z0, kX_f2, signDiag_ket',
    sgn_e1, sgn_e2, proj_ket, if_pos I_e1, if_pos I_e2,
    kH2_e1, kH2_e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_e1_ie, ket_e2_ie]
  ring

theorem not_realizes :
    ¬ RealizesWithDebt (seqL psE) SE (runL psE) WE noDebt
        (fun σ γ ↦ ndL recE cstE psE σ γ) := by
  classical
  intro h
  set I : BitAssignment NN → Prop := imageOn SE (runL psE) with hI
  set Hm : Matrix (Fin (2 ^ NN)) (Fin (2 ^ NN)) ℂ := (Circuit.H w2).eval.1 with hHm
  set M : Matrix (Fin (2 ^ NN)) (Fin (2 ^ NN)) ℂ := proj I * Hmᴴ with hMdef
  have hPP : proj I * proj I = proj I := proj_mul_of_imp (fun _ h ↦ h)
  have hHH : Hmᴴ * Hm = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 (Circuit.H w2).eval.2
    rwa [Matrix.star_eq_conjTranspose] at this
  have hMh : Mᴴ = Hm * proj I := by
    rw [hMdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, proj_conjTranspose]
  have hM : M * Mᴴ ≤ 1 := by
    have : M * Mᴴ = proj I := by
      rw [hMh, hMdef, Matrix.mul_assoc, ← Matrix.mul_assoc Hmᴴ, hHH, Matrix.one_mul, hPP]
    rw [this]
    exact proj_le_one' I
  set ie : Fin (2 ^ NN) := (basisBits NN).symm e1 with hie
  set Θ : CQAssertion (Store ℕ) (2 ^ NN) :=
    fun _ ↦ Observable.conj M hM (Observable.single ie 1) with hΘdef
  have hΘmat : ∀ σ, (Θ σ).1.mat = M * Matrix.single ie ie (1 : ℂ) * Mᴴ := by
    intro σ
    simp [hΘdef, Observable.conj_coe, HermitianMat.conj_apply_mat]
  have hs : Supp Θ I := by
    intro σ
    rw [hΘmat σ]
    have hPM : proj I * M = M := by rw [hMdef, ← Matrix.mul_assoc, hPP]
    have hMP : Mᴴ * proj I = Mᴴ := by rw [hMh, Matrix.mul_assoc, hPP]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPM, Matrix.mul_assoc, hMP]
  have h1 := h Θ (fun _ _ _ _ ↦ rfl) hs (fun _ ↦ 0)
  rw [HermitianMat.le_iff_mulVec_le] at h1
  have h2 := h1 (ket e1 + ket e2)
  clear h1
  -- LHS
  rw [qf_conj] at h2
  simp only [hΘmat] at h2
  rw [qf_mat, qf_single] at h2
  -- RHS
  have eW : ∀ Ξ : CQAssertion (Store ℕ) (2 ^ NN), wp (seqL psE).compile Ξ =
      (wp (hmrDeferred 1 wa).compile (Ξ.qAssign (Circuit.X w0).eval)).qAssign
        (Circuit.X w0).eval := by
    intro Ξ
    rfl
  rw [eW, CQAssertion.qAssign_apply_mat, qf_unit] at h2
  have eH := wp_hmrDeferred_apply 1 wa
    ((withDebt (fun σ γ ↦ ndL recE cstE psE σ γ) Θ).qAssign (Circuit.X w0).eval) (fun _ ↦ 0)
  simp only at eH
  rw [eH, HermitianMat.mat_add, Matrix.add_mulVec, dotProduct_add] at h2
  rw [qf_conj, qf_conj, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h2
  rw [CQAssertion.qAssign_apply_mat, CQAssertion.qAssign_apply_mat, qf_unit, qf_unit] at h2
  simp only [withDebt, Observable.conj_coe] at h2
  rw [qf_conj, qf_conj] at h2
  simp only [hΘmat] at h2
  rw [qf_mat, qf_mat, qf_single, qf_single] at h2
  -- debts
  have hφ0 : ∀ γ, ndL recE cstE psE (Function.update (fun _ ↦ (0:ℤ)) 1 0) γ = 0 := by
    intro γ; simp [ndL, psE, xP, Pc.debt, hmrDebt]
  have hφ1 : ∀ γ, ndL recE cstE psE (Function.update (fun _ ↦ (0:ℤ)) 1 1) γ = γ w0 * γ w2 := by
    intro γ; simp [ndL, psE, xP, Pc.debt, hmrDebt, recE, cstE]
  have hnd : signDiag ((noDebt : Debt ℕ NN) (fun _ ↦ 0)) = 1 := signDiag_zero'
  simp only [hφ0, hφ1] at h2
  rw [hnd] at h2
  rw [hMh, hHm, hI, hie] at h2
  rw [vL_val, v0_val, v1_val] at h2
  have key : star (2 * sqrtHalf) * (2 * sqrtHalf) = (2 : ℂ) := by
    rw [star_mul', star_sqrtHalf, show star (2 : ℂ) = 2 from by simp]
    linear_combination 4 * sqrtHalf_mul_sqrtHalf
  rw [key] at h2
  simp only [star_one, star_zero, mul_one, mul_zero, add_zero] at h2
  rw [Complex.le_def] at h2
  norm_num at h2


theorem not_chain_gen : ¬ (type_of% @G5WalkSpec.Chain.chain_gen) := by
  intro H
  have h := (@H NN recE cstE WE (Or.inl rfl) psE SE noDebt freshE hcompE hWE
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hSE).1
  apply not_realizes
  refine realizesWithDebt_congr_out h ?_
  intro σ γ _
  simp [noDebt]

def lE : List GInstr := [.base (.x 0), .base (.hmr 1 1), .base (.x 0), .base (.r 0)]

theorem hdecompE : translateG (n := NN) lE = seqL psE := by
  rfl

theorem not_walk_load : ¬ (type_of% @G5WalkSpec.Blocks.walk_load_realizes) := by
  intro H
  have h := H lE recE cstE WE (Or.inl rfl) psE SE hdecompE freshE hcompE hWE
    (fun _ _ _ _ _ _ _ _ ↦ rfl) hSE
  rw [hdecompE] at h
  exact not_realizes h

#print axioms not_chain_gen
#print axioms not_walk_load


end BVSem2
