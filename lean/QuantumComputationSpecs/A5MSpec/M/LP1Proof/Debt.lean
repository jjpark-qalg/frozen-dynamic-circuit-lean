/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Phase-debt realizations of dynamic circuits and their composition.

The program text stays linear in the number of measurements (no 2^m branch tree).

Judgment `RealizesWithDebt P S g wr φin φout`:
* `S` valid input basis states, `g` the basis map on them (it only has to be injective on `S`);
* `wr` the store variables that `P` writes (measurement records and scratch outcome bits);
* `φin σ β` the phase debt carried by the *input* basis state `β` (store `σ` before `P`);
* `φout σ' γ` the phase debt carried by the *output* basis state `γ` (store `σ'` after `P`).
  Meaning: for every post-assertion `Θ` that ignores `wr` and lives on `g(S)`, if the rest of the
  program pays the outgoing debt (i.e. the rest realizes `Θ` after the phase `(-1)^(φout σ' γ)` has
  been removed), then `P` behaves on valid inputs exactly as the basis map `g` with incoming debt
  `φin`. A debt block has `φin = 0`, a correction block has `φout = 0`, a clean block has both `0`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Spec.Sound

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Spec

variable {n : ℕ} {Var : Type} [DecidableEq Var]

/-! ## Sign diagonals and debts -/

/-- A phase debt: in store `σ`, the basis state `β` carries the sign `(-1)^(φ σ β)`. -/
abbrev Debt (Var : Type) (n : ℕ) : Type := Store Var → BitAssignment n → ZMod 2

/-- The diagonal sign matrix `|β⟩ ↦ (-1)^(f β) |β⟩`. -/
noncomputable def signDiag (f : BitAssignment n → ZMod 2) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i ↦ bitSign (f (basisBits n i))

theorem bitSign_mul_star (b : ZMod 2) : bitSign b * star (bitSign b) = 1 := by
  rcases bit_cases b with h | h <;> simp [h, bitSign]

theorem signDiag_mul_conjTranspose (f : BitAssignment n → ZMod 2) :
    signDiag f * (signDiag f)ᴴ = 1 := by
  rw [signDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact bitSign_mul_star _

theorem signDiag_le_one (f : BitAssignment n → ZMod 2) : signDiag f * (signDiag f)ᴴ ≤ 1 :=
  (signDiag_mul_conjTranspose f).le

/-- The post-assertion `Θ` seen through the outstanding debt `φ`: in store `σ` it is
`D Θ(σ) D` with `D = signDiag (φ σ)`. -/
noncomputable def withDebt (φ : Debt Var n) (Θ : CQAssertion (Store Var) (2 ^ n)) :
    CQAssertion (Store Var) (2 ^ n) :=
  fun σ ↦ (Θ σ).conj (signDiag (φ σ)) (signDiag_le_one _)

/-- The zero debt. -/
def noDebt : Debt Var n := fun _ _ ↦ 0

/-! ## Basis maps on valid inputs -/

open Classical in
/-- The (partial) basis map `|β⟩ ↦ |g β⟩` for `β ∈ S`, `0` on the other basis states.
It is a partial isometry when `g` is injective on `S`. -/
noncomputable def basisMap (S : BitAssignment n → Prop) (g : BitAssignment n → BitAssignment n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i j ↦ if S (basisBits n j) ∧ g (basisBits n j) = basisBits n i then 1 else 0

/-- The image `g(S)`. -/
def imageOn (S : BitAssignment n → Prop) (g : BitAssignment n → BitAssignment n) :
    BitAssignment n → Prop :=
  fun γ ↦ ∃ β, S β ∧ g β = γ

/-- `Θ` does not depend on the store variables in `W`. -/
def Ignores (W : Var → Prop) (Θ : CQAssertion (Store Var) (2 ^ n)) : Prop :=
  ∀ (σ : Store Var) (v : Var) (val : ℤ), W v → Θ (Function.update σ v val) = Θ σ

/-- A debt that does not depend on the store variables in `W`. -/
def DebtIgnores (W : Var → Prop) (φ : Debt Var n) : Prop :=
  ∀ (σ : Store Var) (v : Var) (val : ℤ) (β : BitAssignment n), W v →
    φ (Function.update σ v val) β = φ σ β

/-! ## The judgment -/

/-- **Realization with phase debt** (see the file header). -/
def RealizesWithDebt (P : DynamicCircuit Var n) (S : BitAssignment n → Prop)
    (g : BitAssignment n → BitAssignment n) (wr : Var → Prop) (φin φout : Debt Var n) : Prop :=
  ∀ Θ : CQAssertion (Store Var) (2 ^ n), Ignores wr Θ → Supp Θ (imageOn S g) →
    ∀ σ : Store Var,
      (Θ σ).1.conj (signDiag (φin σ) * (basisMap S g)ᴴ) ≤ (wp P.compile (withDebt φout Θ) σ).1

/-- Clean realization on valid inputs: no incoming and no outgoing debt. -/
abbrev RealizesCleanOn (P : DynamicCircuit Var n) (S : BitAssignment n → Prop)
    (g : BitAssignment n → BitAssignment n) (wr : Var → Prop) : Prop :=
  RealizesWithDebt P S g wr noDebt noDebt

/-! ## Composition (statements and proofs) -/

/-- **Sequential composition.** The outgoing debt of `P₁` must be literally the incoming debt of
`P₂`; use `realizesWithDebt_congr_out` / `_congr_in` to rewrite debts on the relevant states. -/
theorem realizesWithDebt_seq {P₁ P₂ : DynamicCircuit Var n} {S₁ S₂ : BitAssignment n → Prop}
    {g₁ g₂ : BitAssignment n → BitAssignment n} {wr₁ wr₂ : Var → Prop} {φa φb φc : Debt Var n}
    (h₁ : RealizesWithDebt P₁ S₁ g₁ wr₁ φa φb) (h₂ : RealizesWithDebt P₂ S₂ g₂ wr₂ φb φc)
    (h12 : ∀ β, S₁ β → S₂ (g₁ β)) (hinj : ∀ β β', S₂ β → S₂ β' → g₂ β = g₂ β' → β = β') :
    RealizesWithDebt (.seq P₁ P₂) S₁ (g₂ ∘ g₁) (fun v ↦ wr₁ v ∨ wr₂ v) φa φc := by
  intro Θ hΘ hs σ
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
  have hM2 : (basisMap S₂ g₂)ᴴ * basisMap S₂ g₂ = proj S₂ := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, hbk, proj_ket]
    by_cases hb : S₂ β
    · rw [if_pos hb, if_pos hb]
      funext i
      rw [hMH]
      simp only [ket, basisState, Pi.single_apply]
      by_cases hi : i = (basisBits n).symm β
      · subst hi; simp [hb]
      · have hne : ¬ (S₂ (basisBits n i) ∧ g₂ (basisBits n i) = g₂ β) := by
          rintro ⟨h1, h2⟩
          apply hi
          rw [← hinj _ _ h1 hb h2, Equiv.symm_apply_apply]
        rw [if_neg hne, if_neg hi]
    · rw [if_neg hb, if_neg hb, Matrix.mulVec_zero]
  have hle : (basisMap S₂ g₂)ᴴ * ((basisMap S₂ g₂)ᴴ)ᴴ ≤ 1 := by
    rw [Matrix.conjTranspose_conjTranspose, hM2]; exact hproj_le S₂
  let Θ₁ : CQAssertion (Store Var) (2 ^ n) := Θ.conj (basisMap S₂ g₂)ᴴ hle
  have hΘ₁ : Ignores wr₁ Θ₁ := by
    intro σ' v val hv
    simp only [Θ₁, CQAssertion.conj_apply, hΘ σ' v val (Or.inl hv)]
  have hP : proj (imageOn S₁ (g₂ ∘ g₁)) * basisMap S₂ g₂ * proj (imageOn S₁ g₁) =
      proj (imageOn S₁ (g₂ ∘ g₁)) * basisMap S₂ g₂ := by
    apply matrix_ext_ket; intro β
    simp only [← Matrix.mulVec_mulVec]
    rw [proj_ket (imageOn S₁ g₁)]
    by_cases h1 : imageOn S₁ g₁ β
    · rw [if_pos h1]
    · rw [if_neg h1, Matrix.mulVec_zero, Matrix.mulVec_zero, hbk]
      by_cases h2 : S₂ β
      · rw [if_pos h2, proj_ket, if_neg]
        rintro ⟨β₁, hβ₁, he⟩
        exact h1 ⟨β₁, hβ₁, hinj _ _ (h12 _ hβ₁) h2 he⟩
      · rw [if_neg h2, Matrix.mulVec_zero]
  have hP' : proj (imageOn S₁ g₁) * (basisMap S₂ g₂)ᴴ * proj (imageOn S₁ (g₂ ∘ g₁)) =
      (basisMap S₂ g₂)ᴴ * proj (imageOn S₁ (g₂ ∘ g₁)) := by
    have := congrArg Matrix.conjTranspose hP
    simpa only [Matrix.conjTranspose_mul, proj_conjTranspose, Matrix.mul_assoc] using this
  have hs₁ : Supp Θ₁ (imageOn S₁ g₁) := by
    intro σ'
    simp only [Θ₁, CQAssertion.conj_apply, Observable.conj_coe, HermitianMat.conj_apply_mat,
      Matrix.conjTranspose_conjTranspose]
    calc proj (imageOn S₁ g₁) * ((basisMap S₂ g₂)ᴴ * (Θ σ').1.mat * basisMap S₂ g₂) *
          proj (imageOn S₁ g₁)
        = proj (imageOn S₁ g₁) * ((basisMap S₂ g₂)ᴴ * (proj (imageOn S₁ (g₂ ∘ g₁)) *
            (Θ σ').1.mat * proj (imageOn S₁ (g₂ ∘ g₁))) * basisMap S₂ g₂) *
            proj (imageOn S₁ g₁) := by rw [hs σ']
      _ = (proj (imageOn S₁ g₁) * (basisMap S₂ g₂)ᴴ * proj (imageOn S₁ (g₂ ∘ g₁))) *
            (Θ σ').1.mat *
            (proj (imageOn S₁ (g₂ ∘ g₁)) * basisMap S₂ g₂ * proj (imageOn S₁ g₁)) := by
          simp only [Matrix.mul_assoc]
      _ = ((basisMap S₂ g₂)ᴴ * proj (imageOn S₁ (g₂ ∘ g₁))) * (Θ σ').1.mat *
            (proj (imageOn S₁ (g₂ ∘ g₁)) * basisMap S₂ g₂) := by rw [hP, hP']
      _ = (basisMap S₂ g₂)ᴴ * (proj (imageOn S₁ (g₂ ∘ g₁)) * (Θ σ').1.mat *
            proj (imageOn S₁ (g₂ ∘ g₁))) * basisMap S₂ g₂ := by simp only [Matrix.mul_assoc]
      _ = (basisMap S₂ g₂)ᴴ * (Θ σ').1.mat * basisMap S₂ g₂ := by rw [hs σ']
  have hs₂ : Supp Θ (imageOn S₂ g₂) :=
    supp_mono hs fun γ ⟨β₁, hβ₁, he⟩ ↦ ⟨g₁ β₁, h12 _ hβ₁, he⟩
  have hle₂ : withDebt φb Θ₁ ≤ wp P₂.compile (withDebt φc Θ) := by
    intro σ'
    have h2 := h₂ Θ (fun σ'' v val hv ↦ hΘ σ'' v val (Or.inr hv)) hs₂ σ'
    change (withDebt φb Θ₁ σ').1 ≤ (wp P₂.compile (withDebt φc Θ) σ').1
    refine Eq.trans_le ?_ h2
    simp only [withDebt, Θ₁, CQAssertion.conj_apply, Observable.conj_coe, HermitianMat.conj_conj]
  have hM12 : basisMap S₂ g₂ * basisMap S₁ g₁ = basisMap S₁ (g₂ ∘ g₁) := by
    apply matrix_ext_ket; intro β
    rw [← Matrix.mulVec_mulVec, hbk S₁ g₁, hbk S₁ (g₂ ∘ g₁)]
    by_cases hb : S₁ β
    · rw [if_pos hb, if_pos hb, hbk, if_pos (h12 _ hb)]
      rfl
    · rw [if_neg hb, if_neg hb, Matrix.mulVec_zero]
  have h1 := h₁ Θ₁ hΘ₁ hs₁ σ
  have hmono : (wp P₁.compile (withDebt φb Θ₁) σ).1 ≤
      (wp P₁.compile (wp P₂.compile (withDebt φc Θ)) σ).1 := wp_mono P₁.compile hle₂ σ
  refine Eq.trans_le ?_ (h1.trans hmono)
  simp only [Θ₁, CQAssertion.conj_apply, Observable.conj_coe, HermitianMat.conj_conj]
  rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hM12]

/-- **Frame rule for debts.** A debt `ψ` that `P` does not touch (it ignores the variables `P`
writes) passes through `P`, transported by the basis map. -/
theorem realizesWithDebt_frame {P : DynamicCircuit Var n} {S : BitAssignment n → Prop}
    {g : BitAssignment n → BitAssignment n} {wr : Var → Prop} {φin φout ψ : Debt Var n}
    (h : RealizesWithDebt P S g wr φin φout) (hψ : DebtIgnores wr ψ) :
    RealizesWithDebt P S g wr (fun σ β ↦ φin σ β + ψ σ (g β)) (fun σ γ ↦ φout σ γ + ψ σ γ) := by
  intro Θ hΘ hs σ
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
  have hdc : ∀ (T : BitAssignment n → Prop) (f : BitAssignment n → ZMod 2),
      proj T * signDiag f = signDiag f * proj T := by
    intro T f
    simp only [proj, signDiag, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hΘ' : Ignores wr (withDebt ψ Θ) := by
    intro σ' v val hv
    have e : ψ (Function.update σ' v val) = ψ σ' := funext fun β ↦ hψ σ' v val β hv
    simp only [withDebt, e, hΘ σ' v val hv]
  have hs' : Supp (withDebt ψ Θ) (imageOn S g) := by
    intro σ'
    simp only [withDebt, Observable.conj_coe, HermitianMat.conj_apply_mat, hsh]
    have h1 := hdc (imageOn S g) (ψ σ')
    calc proj (imageOn S g) * (signDiag (ψ σ') * (Θ σ').1.mat * signDiag (ψ σ')) *
          proj (imageOn S g)
        = (proj (imageOn S g) * signDiag (ψ σ')) * (Θ σ').1.mat *
            (signDiag (ψ σ') * proj (imageOn S g)) := by simp only [Matrix.mul_assoc]
      _ = (signDiag (ψ σ') * proj (imageOn S g)) * (Θ σ').1.mat *
            (proj (imageOn S g) * signDiag (ψ σ')) := by rw [h1]
      _ = signDiag (ψ σ') * (proj (imageOn S g) * (Θ σ').1.mat * proj (imageOn S g)) *
            signDiag (ψ σ') := by simp only [Matrix.mul_assoc]
      _ = signDiag (ψ σ') * (Θ σ').1.mat * signDiag (ψ σ') := by rw [hs σ']
  have hw : withDebt φout (withDebt ψ Θ) = withDebt (fun σ γ ↦ φout σ γ + ψ σ γ) Θ := by
    apply cq_ext; intro σ'
    simp only [withDebt, Observable.conj_coe, HermitianMat.conj_apply_mat, hsadd,
      Matrix.conjTranspose_mul, hsh, Matrix.mul_assoc]
  have hMD : (basisMap S g)ᴴ * signDiag (ψ σ) =
      signDiag (fun β ↦ ψ σ (g β)) * (basisMap S g)ᴴ := by
    have e : signDiag (ψ σ) * basisMap S g = basisMap S g * signDiag (fun β ↦ ψ σ (g β)) := by
      apply matrix_ext_ket; intro β
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsk (fun β ↦ ψ σ (g β)),
        Matrix.mulVec_smul, hbk]
      split_ifs with hb
      · rw [hsk]
      · simp
    have := congrArg Matrix.conjTranspose e
    simpa only [Matrix.conjTranspose_mul, hsh] using this
  have hl := h (withDebt ψ Θ) hΘ' hs' σ
  rw [hw] at hl
  refine Eq.trans_le ?_ hl
  have eM : signDiag (fun β ↦ φin σ β + ψ σ (g β)) * (basisMap S g)ᴴ =
      signDiag (φin σ) * (basisMap S g)ᴴ * signDiag (ψ σ) := by
    rw [hsadd, Matrix.mul_assoc, Matrix.mul_assoc, hMD]
  simp only [withDebt, Observable.conj_coe, HermitianMat.conj_conj]
  rw [eM]

/-- Debts only matter on the valid outputs `g(S)`. -/
theorem realizesWithDebt_congr_out {P : DynamicCircuit Var n} {S : BitAssignment n → Prop}
    {g : BitAssignment n → BitAssignment n} {wr : Var → Prop} {φin φout φout' : Debt Var n}
    (h : RealizesWithDebt P S g wr φin φout)
    (he : ∀ σ γ, imageOn S g γ → φout σ γ = φout' σ γ) :
    RealizesWithDebt P S g wr φin φout' := by
  intro Θ hΘ hs σ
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
  have hw : withDebt φout' Θ = withDebt φout Θ := by
    apply cq_ext
    intro σ'
    simp only [withDebt, Observable.conj_coe, HermitianMat.conj_apply_mat]
    have key := conj_eq_of_mul_proj (signDiag (φout' σ'))ᴴ (signDiag (φout σ'))ᴴ (Θ σ').1.mat
      (proj (imageOn S g)) (hs σ') ?_ (proj_conjTranspose _)
    · simpa only [Matrix.conjTranspose_conjTranspose] using key
    · rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      apply matrix_ext_ket
      intro β
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj_ket]
      split_ifs with hb
      · rw [hsk, hsk, he σ' β hb]
      · simp
  rw [hw]
  exact h Θ hΘ hs σ

/-- Debts only matter on the valid inputs `S`. -/
theorem realizesWithDebt_congr_in {P : DynamicCircuit Var n} {S : BitAssignment n → Prop}
    {g : BitAssignment n → BitAssignment n} {wr : Var → Prop} {φin φin' φout : Debt Var n}
    (h : RealizesWithDebt P S g wr φin φout) (he : ∀ σ β, S β → φin σ β = φin' σ β) :
    RealizesWithDebt P S g wr φin' φout := by
  intro Θ hΘ hs σ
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
  have hM : signDiag (φin' σ) * (basisMap S g)ᴴ = signDiag (φin σ) * (basisMap S g)ᴴ := by
    have h2 : basisMap S g * signDiag (φin' σ) = basisMap S g * signDiag (φin σ) := by
      apply matrix_ext_ket
      intro β
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsk, hsk, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hbk]
      split_ifs with hb
      · rw [he σ β hb]
      · simp
    have := congrArg Matrix.conjTranspose h2
    simpa only [Matrix.conjTranspose_mul, hsh] using this
  rw [hM]
  exact h Θ hΘ hs σ

/-- **Closure.** A clean realization whose valid inputs are exactly the zero-ancilla states and
whose basis map is a permutation `f` of the target register (ancillas stay zero) is a
`RealizesCleanSubroutine` of the library, with the permutation unitary of `f`. -/
theorem realizesCleanSubroutine_of_cleanOn {k a : ℕ} (rT : QRegister k n) (rA : QRegister a n)
    (hd : rT.DisjointWires rA) (hcover : ∀ w : Wire n, (∃ i, rT i = w) ∨ (∃ j, rA j = w))
    (f : Equiv.Perm (Fin (2 ^ k))) (P : DynamicCircuit Var n)
    (g : BitAssignment n → BitAssignment n) (wr : Var → Prop)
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
  have hgh : ∀ β, (∀ j, β (rA j) = 0) → g β = hf β := by
    intro β hβ
    funext w
    rcases hcover w with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hT, ← (hg β hβ).2, hloc]
    · rw [hA, (hg β hβ).1 j, hβ j]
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
    rcases hcover w with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hT, hlβ, Equiv.apply_symm_apply, hloc]
    · rw [hA, hβA j, hγ j]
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

end LP1Spec
