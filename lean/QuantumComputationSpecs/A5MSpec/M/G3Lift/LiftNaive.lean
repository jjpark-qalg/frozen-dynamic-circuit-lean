/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Deleting `hcover` alone from the closure theorem gives a false statement. Counterexample: `n
= 1`, empty target and ancilla registers (`k = a = 0`), `f = id`, `P = X q0`, `g = xPerm q0`. The
hypotheses hold (`X` cleanly realizes its basis map; with an empty target the target condition is
trivial), but `X q0` does not implement the identity on the whole 1-wire system: with `M = |0⟩⟨0|`
and the input state `|0⟩⟨0|` (store `0`), the pre-expectation is `1` and the post-expectation is
`0`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G3Lift.Defs

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder QHLExpectation

namespace G3Lift

open LP1Spec LP1Proof

/-- The all-zero store. -/
def σ0 : Store ℕ := fun _ ↦ 0

/-- The all-zero basis state on one wire. -/
def β0 : BitAssignment 1 := fun _ ↦ 0

/-- Its index. -/
noncomputable def i0 : Fin (2 ^ 1) := (basisBits 1).symm β0

open Classical in
/-- The cq-state `|0⟩⟨0|` in store `σ0`. -/
noncomputable def Δ0 : CQState (Store ℕ) (2 ^ 1) :=
  ⟨fun σ ↦ if σ = σ0 then PartialDensityOperator.single i0 1 else 0, 1, by
    have : (fun σ ↦ (if σ = σ0 then PartialDensityOperator.single i0 1 else 0 :
        PartialDensityOperator (Fin (2 ^ 1))).trace) = fun σ ↦ if σ = σ0 then 1 else 0 := by
      funext σ
      split_ifs
      · simp
      · simp [PartialDensityOperator.trace_zero]
    rw [this]
    exact hasSum_ite_eq σ0 1, le_rfl⟩

theorem trace_mul_single' (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (i : Fin (2 ^ 1)) :
    (A * Matrix.single i i (1 : ℂ)).trace = A i i := by
  fin_cases i <;> simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]

theorem expect_Δ0 (θ : CQAssertion (Store ℕ) (2 ^ 1)) :
    expect Δ0 θ = RCLike.re ((θ σ0).1.mat i0 i0) := by
  classical
  rw [expect_eq_tsum, tsum_eq_single σ0]
  · have h : (Δ0 σ0).1 = HermitianMat.single i0 1 := by
      simp [Δ0]
    rw [h, HermitianMat.inner_eq_re_trace]
    congr 1
    simp only [HermitianMat.single_mat]
    simpa using trace_mul_single' (θ σ0).1.mat i0
  · intro σ hσ
    have h : Δ0 σ = 0 := by simp [Δ0, hσ]
    rw [h]
    simp

theorem entry_eq (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) :
    A i0 i0 = (A *ᵥ ket β0) i0 := by
  simp [ket, basisState, i0, Matrix.mulVec_single_one]

/-- `NaiveG5'` is false. -/
theorem naiveG5'_false' : ¬ NaiveG5' := by
  classical
  intro H
  let rT : QRegister 0 1 := ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩⟩
  let rA : QRegister 0 1 := ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩⟩
  have hd : rT.DisjointWires rA :=
    Set.disjoint_left.mpr fun _ ⟨i, _⟩ ↦ i.elim0
  let q : Wire 1 := 0
  let f : Equiv.Perm (Fin (2 ^ 0)) := Equiv.refl _
  have hreal : RealizesCleanOn (.circuit (Circuit.X q) : DynamicCircuit ℕ 1)
      (fun β ↦ ∀ j, β (rA j) = 0) (xPerm q) (fun w ↦ w = 0) :=
    circuit_debt 0 (Circuit.X q) _ (xPerm q) (eval_X q) noDebt (fun _ _ _ _ _ ↦ rfl)
  have hsub := H rT rA hd f (.circuit (Circuit.X q)) (xPerm q) (fun w ↦ w = 0)
    (fun β _ ↦ ⟨fun j ↦ j.elim0, Fin.ext (by
      have h1 := (localIdx rT (xPerm q β)).isLt
      have h2 := (f (localIdx rT β)).isLt
      simp only [_root_.pow_zero, Nat.lt_one_iff] at h1 h2
      omega)⟩) hreal
  -- the observable `|0⟩⟨0|`
  have hT := hsub (Observable.single i0 1)
  have hle := hT Δ0
  rw [← expect_wp, expect_Δ0, expect_Δ0] at hle
  -- the ancilla projector of the empty register is `1`
  have hP : rA.basisOutcomeProjector 0 = 1 := by
    rw [ancProj_eq]
    apply matrix_ext_ket
    intro β
    rw [proj_ket, if_pos (show Clean rA β from fun j ↦ Fin.elim0 j), Matrix.one_mulVec]
  -- the target unitary is `1`
  have hE : (rT.embedUnitary (permutationUnitary f)).1 = 1 := by
    apply matrix_ext_ket
    intro β
    rw [QRegister.embedUnitary_val]
    change rT.embedMatrix ((f⁻¹).permMatrix ℂ) *ᵥ ket β = _
    rw [embedMatrix_permMatrix_mulVec_ket, Matrix.one_mulVec]
    congr 1
    funext x
    exact writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨i, _⟩; exact i.elim0)
  -- the circuit
  have hU : (QRegister.singleton q).embedUnitary PrimitiveGate.X.eval = gU (xPerm q) :=
    eval_X q
  simp only [CQAssertion.restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat,
    CQAssertion.qAssign_apply_mat, hP, hE, DynamicCircuit.compile_circuit, Circuit.compile,
    wp_qAssign] at hle
  rw [hU] at hle
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hle
  have hS : (↑↑(Observable.single i0 1) : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) =
      Matrix.single i0 i0 1 := by
    simp [Observable.single]
  rw [hS] at hle
  have hne : xPerm q β0 ≠ β0 := by
    intro h
    have := congrFun h q
    simp [β0, xPerm_apply] at this
  have hj : (basisBits 1).symm (xPerm q β0) ≠ i0 := fun e ↦ hne ((basisBits 1).symm.injective e)
  have hR : (((gU (xPerm q)).1ᴴ * Matrix.single i0 i0 (1 : ℂ) * (gU (xPerm q)).1 :
      Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) i0 i0 = 0 := by
    refine (entry_eq ((gU (xPerm q)).1ᴴ * Matrix.single i0 i0 (1 : ℂ) * (gU (xPerm q)).1)).trans ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gU_ket]
    have : (Matrix.single i0 i0 (1 : ℂ)) *ᵥ ket (xPerm q β0) = 0 := by
      funext x
      simp only [ket, basisState, Matrix.mulVec_single_one]
      rw [Matrix.col_apply, Matrix.single_apply, if_neg (fun h1 ↦ hj h1.2.symm)]
      rfl
    rw [this, Matrix.mulVec_zero]
    rfl
  rw [hR] at hle
  simp at hle
  norm_num at hle

end G3Lift
