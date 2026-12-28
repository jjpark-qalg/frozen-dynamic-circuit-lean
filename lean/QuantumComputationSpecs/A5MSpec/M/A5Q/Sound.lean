/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

A small reversible language `RProg` (X, CNOT, clean AND compute and measured erasure), its compilation
to dynamic circuits, and its soundness for the library predicate.  Used by the general table circuit.
-/
/-
soundness layer for classical (basis-permuting) dynamic circuits built from
`X`, `CNOT`, temporary-AND compute (`DynamicCircuit.andCompute`, 4 `T`) and measurement-based AND
uncompute (`DynamicCircuit.andUncompute`, 0 `T`).

Attribution: the section `KetCopy` below reproduces basis-ket helper lemmas that are `private` in
`QuantumComputation/Circuits/Toffoli.lean` of google-deepmind/formal-quantum-computation
(main branch, commit 489edc7039aa4cdded53724b39ea90e33d2c88b4).
Copyright 2026 Google LLC. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Only `private` was removed and the namespace changed.
Everything after `KetCopy` is new.
-/
module

public import QuantumComputationSpecs.A5MSpec.Prelude
public import QuantumComputation.Circuits.Toffoli

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation
open CQAssertion (restrictToZeroAncilla restrictToZeroAncilla_coe)

namespace A5Q.Lk

variable {n : ℕ}

section KetCopy
noncomputable abbrev ket (β : BitAssignment n) : Fin (2 ^ n) → ℂ :=
  basisState ((basisBits n).symm β)

theorem single_eq_ket (g : Fin (2 ^ n)) :
    (Pi.single g 1 : Fin (2 ^ n) → ℂ) = ket (basisBits n g) := by
  simp [ket, basisState]

theorem matrix_ext_ket {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ β, A *ᵥ ket β = B *ᵥ ket β) : A = B := by
  ext i j
  have := congrFun (h (basisBits n j)) i
  simpa [← single_eq_ket, Matrix.mulVec_single_one] using this

noncomputable def writeReg {k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) : BitAssignment n :=
  basisBits n (r.replaceIndex ((basisBits n).symm β) ((basisBits k).symm γ))

@[simp]
theorem writeReg_apply_reg {k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (i : Fin k) : writeReg β r γ (r i) = γ i := by
  simp [writeReg, QRegister.basisBits_replaceIndex_apply]

theorem writeReg_apply_of_not_mem {k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (w : Wire n) (hw : w ∉ Set.range r.wires) :
    writeReg β r γ w = β w := by
  simp [writeReg, QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hw]

theorem writeReg_eq_update {k : ℕ} (β : BitAssignment n) (r : QRegister k n)
    (γ : BitAssignment k) (i₀ : Fin k) (hγ : ∀ i, i ≠ i₀ → γ i = β (r i)) :
    writeReg β r γ = Function.update β (r i₀) (γ i₀) := by
  funext w
  by_cases hw : w ∈ Set.range r.wires
  · obtain ⟨i, rfl⟩ := hw
    rw [writeReg_apply_reg]
    by_cases hi : i = i₀
    · subst hi
      simp
    · rw [Function.update_of_ne (fun h ↦ hi (r.wires.injective h)), hγ i hi]
  · rw [writeReg_apply_of_not_mem _ _ _ _ hw, Function.update_of_ne]
    exact fun h ↦ hw ⟨i₀, h.symm⟩

noncomputable abbrev localIdx {k : ℕ} (r : QRegister k n) (β : BitAssignment n) :
    Fin (2 ^ k) :=
  (basisBits k).symm (fun i ↦ β (r i))

theorem embedMatrix_mulVec_ket {k : ℕ} (r : QRegister k n)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (β : BitAssignment n) :
    r.embedMatrix A *ᵥ ket β =
      ∑ l : Fin (2 ^ k), A l (localIdx r β) • ket (writeReg β r (basisBits k l)) := by
  have hext : r.extractIndex ((basisBits n).symm β) = localIdx r β := by
    simp [QRegister.extractIndex]
  have hcol (j : Fin (2 ^ k)) :
      A *ᵥ Pi.single j 1 = ∑ l : Fin (2 ^ k), A l j • Pi.single l 1 := by
    funext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [ket, basisState, r.embedMatrix_mulVec_single_factors, hext, hcol,
    QRegister.tensorState_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [QRegister.tensorState_smul_left, QRegister.tensorState_single_replaceIndex]
  simp [writeReg, ket, basisState]

theorem embedMatrix_permMatrix_mulVec_ket {k : ℕ} (r : QRegister k n)
    (σ : Equiv.Perm (Fin (2 ^ k))) (β : BitAssignment n) :
    r.embedMatrix (σ.permMatrix ℂ) *ᵥ ket β =
      ket (writeReg β r (basisBits k (σ.symm (localIdx r β)))) := by
  rw [embedMatrix_mulVec_ket, Finset.sum_eq_single (σ.symm (localIdx r β))]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro l _ hl
    have : σ l ≠ localIdx r β := fun h ↦ hl (by rw [← h, Equiv.symm_apply_apply])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, this]
  · simp

theorem singleton_embedMatrix_mulVec_ket (q : Wire n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (β : BitAssignment n) :
    (QRegister.singleton q).embedMatrix A *ᵥ ket β =
      A 0 (if β q = 0 then 0 else 1) • ket (Function.update β q 0) +
        A 1 (if β q = 0 then 0 else 1) • ket (Function.update β q 1) := by
  have hloc : localIdx (QRegister.singleton q) β = if β q = 0 then 0 else 1 := by
    have h : ∀ b : ZMod 2,
        ((basisBits 1).symm (fun _ ↦ b) : Fin 2) = if b = 0 then 0 else 1 := by decide
    exact h (β q)
  have hw (l : Fin 2) (b : ZMod 2) (hb : basisBits 1 l = fun _ ↦ b) :
      writeReg β (QRegister.singleton q) (basisBits 1 l) = Function.update β q b := by
    rw [writeReg_eq_update _ _ _ 0 (fun i hi ↦ absurd (Subsingleton.elim i 0) hi), hb]
    rfl
  rw [embedMatrix_mulVec_ket, hloc]
  change ∑ l : Fin 2, _ = _
  rw [Fin.sum_univ_two, hw 0 0 (by decide), hw 1 1 (by decide)]

abbrev bitSign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

abbrev bitPhaseI (b : ZMod 2) : ℂ := if b = 0 then 1 else Complex.I

noncomputable def omega8 : ℂ := (1 + Complex.I) / (√2 : ℂ)

noncomputable abbrev bitPhaseT (b : ZMod 2) : ℂ := if b = 0 then 1 else omega8

noncomputable abbrev bitPhaseTInv (b : ZMod 2) : ℂ :=
  bitSign b * bitPhaseI b * bitPhaseT b

noncomputable def sqrtHalf : ℂ := √(1 / 2)

theorem sqrtHalf_mul_sqrtHalf : sqrtHalf * sqrtHalf = 1 / 2 := by
  dsimp [sqrtHalf]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem sqrtHalf_sq : sqrtHalf ^ 2 = 1 / 2 := by
  linear_combination sqrtHalf_mul_sqrtHalf

theorem star_sqrtHalf : star sqrtHalf = sqrtHalf := by
  dsimp [sqrtHalf]
  exact Complex.conj_ofReal _

theorem omega8_mul_omega8 : omega8 * omega8 = Complex.I := by
  dsimp [omega8]
  have h2 : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  calc ((1 + Complex.I) / (√2 : ℂ)) * ((1 + Complex.I) / (√2 : ℂ))
      = (1 + 2 * Complex.I + Complex.I * Complex.I) /
          ((√2 : ℂ) * (√2 : ℂ)) := by ring
    _ = Complex.I := by rw [Complex.I_mul_I, h2]; ring

theorem omega8_sq : omega8 ^ 2 = Complex.I := by
  linear_combination omega8_mul_omega8

theorem omega8_pow_four : omega8 ^ 4 = -1 := by
  linear_combination (omega8 ^ 2 + Complex.I) * omega8_mul_omega8 + Complex.I_mul_I

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := rfl

theorem eval_seq_mulVec (c₁ c₂ : Circuit n) (ψ : Fin (2 ^ n) → ℂ) :
    (Circuit.seq c₁ c₂).eval.1 *ᵥ ψ = c₂.eval.1 *ᵥ c₁.eval.1 *ᵥ ψ := by
  rw [Circuit.eval_seq, Matrix.mulVec_mulVec]
  rfl

theorem ket_X (q : Wire n) (β : BitAssignment n) :
    (Circuit.X q).eval.1 *ᵥ ket β = ket (Function.update β q (β q + 1)) := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![0, 1; 1, 0] *ᵥ _ = _
  rw [singleton_embedMatrix_mulVec_ket]
  rcases bit_cases (β q) with hb | hb <;> simp [hb, one_add_one_zmod2]

theorem ket_Z (q : Wire n) (β : BitAssignment n) :
    (Circuit.Z q).eval.1 *ᵥ ket β = bitSign (β q) • ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![1, 0; 0, -1] *ᵥ _ = _
  rw [singleton_embedMatrix_mulVec_ket]
  have e := Function.update_eq_self q β
  rcases bit_cases (β q) with hb | hb <;> rw [hb] at e <;> simp [hb, e]

theorem ket_S (q : Wire n) (β : BitAssignment n) :
    (Circuit.S q).eval.1 *ᵥ ket β = bitPhaseI (β q) • ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![1, 0; 0, Complex.I] *ᵥ _ = _
  rw [singleton_embedMatrix_mulVec_ket]
  have e := Function.update_eq_self q β
  rcases bit_cases (β q) with hb | hb <;> rw [hb] at e <;> simp [hb, e]

theorem ket_T (q : Wire n) (β : BitAssignment n) :
    (Circuit.T q).eval.1 *ᵥ ket β = bitPhaseT (β q) • ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix !![1, 0; 0, omega8] *ᵥ _ = _
  rw [singleton_embedMatrix_mulVec_ket]
  have e := Function.update_eq_self q β
  rcases bit_cases (β q) with hb | hb <;> rw [hb] at e <;> simp [hb, e]

theorem ket_T_inv (q : Wire n) (β : BitAssignment n) :
    (Circuit.T q).inverse.eval.1 *ᵥ ket β = bitPhaseTInv (β q) • ket β := by
  change (Circuit.T q ;;ᶜ (Circuit.S q ;;ᶜ (Circuit.Z q ;;ᶜ .identity))).eval.1 *ᵥ ket β = _
  simp only [eval_seq_mulVec, Circuit.eval_identity, Submonoid.coe_one, Matrix.one_mulVec,
    ket_T, ket_S, ket_Z, Matrix.mulVec_smul, smul_smul, bitPhaseTInv]
  congr 1
  ring

theorem ket_H (q : Wire n) (β : BitAssignment n) :
    (Circuit.H q).eval.1 *ᵥ ket β =
      sqrtHalf • (ket (Function.update β q 0) +
        bitSign (β q) • ket (Function.update β q 1)) := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval]
  change (QRegister.singleton q).embedMatrix
    (√(1 / 2) • !![(1 : ℂ), 1; 1, -1]) *ᵥ _ = _
  rw [singleton_embedMatrix_mulVec_ket]
  rcases bit_cases (β q) with hb | hb <;> simp [hb, sqrtHalf, smul_add, Complex.real_smul]

theorem ket_CNOT (c t : Wire n) (h : c ≠ t) (β : BitAssignment n) :
    (Circuit.CNOT c t h).eval.1 *ᵥ ket β = ket (Function.update β t (β t + β c)) := by
  rw [Circuit.eval_gate, QRegister.embedUnitary_val, PrimitiveGate.eval_cnot_val,
    embedMatrix_permMatrix_mulVec_ket]
  have hloc : ∀ γ : BitAssignment 2,
      basisBits 2 ((Equiv.swap (1 : Fin 4) 3).symm ((basisBits 2).symm γ)) =
        Function.update γ 1 (γ 1 + γ 0) := by decide
  rw [localIdx, hloc, writeReg_eq_update _ _ _ 1]
  · simp
  · intro i hi
    fin_cases i
    · simp
    · exact absurd rfl hi

theorem ket_TOFF (c₁ c₂ t : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (β : BitAssignment n) :
    (Circuit.TOFF c₁ c₂ t h₁₂ h₁t h₂t).eval.1 *ᵥ ket β =
      ket (Function.update β t (β t + β c₁ * β c₂)) := by
  rw [Circuit.eval_gate, QRegister.embedUnitary_val, PrimitiveGate.eval_toffoli_val,
    embedMatrix_permMatrix_mulVec_ket]
  have hloc : ∀ γ : BitAssignment 3,
      basisBits 3 ((Equiv.swap (3 : Fin 8) 7).symm ((basisBits 3).symm γ)) =
        Function.update γ 2 (γ 2 + γ 0 * γ 1) := by decide
  rw [localIdx, hloc, writeReg_eq_update _ _ _ 2]
  · simp
  · intro i hi
    fin_cases i
    · simp
    · simp
    · exact absurd rfl hi

theorem ket_projector (q : Wire n) (o : Fin 2) (β : BitAssignment n) :
    (QRegister.singleton q).basisOutcomeProjector o *ᵥ ket β =
      if β q = (o.val : ZMod 2) then ket β else 0 := by
  rw [ket, basisState, QRegister.basisOutcomeProjector_mulVec_single]
  have h : ∀ (b : ZMod 2) (o : Fin 2),
      (((basisBits 1).symm (fun _ ↦ b) : Fin 2) = o ↔ b = (o.val : ZMod 2)) := by decide
  have hext : (QRegister.singleton q).extractIndex ((basisBits n).symm β) =
      (basisBits 1).symm (fun _ ↦ β q) := by
    simp [QRegister.extractIndex]
  simp only [hext]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd ((h _ _).1 h1) h2 |
    exact absurd ((h _ _).2 h2) h1

theorem ket_projector_zero (q : Wire n) (β : BitAssignment n) :
    (QRegister.singleton q).basisOutcomeProjector 0 *ᵥ ket β =
      if β q = 0 then ket β else 0 :=
  ket_projector q 0 β

theorem ket_projector_one (q : Wire n) (β : BitAssignment n) :
    (QRegister.singleton q).basisOutcomeProjector 1 *ᵥ ket β =
      if β q = 1 then ket β else 0 :=
  ket_projector q 1 β

noncomputable def phase4T (c₁ c₂ a : ZMod 2) : ℂ :=
  bitPhaseT (a + c₂ + c₁) * bitPhaseTInv (a + c₂) * bitPhaseT a * bitPhaseTInv (a + c₁)

theorem phase4T_eq (c₁ c₂ a : ZMod 2) :
    phase4T c₁ c₂ a =
      if c₁ * c₂ = 0 then 1 else if a = 0 then -Complex.I else Complex.I := by
  rcases bit_cases c₁ with rfl | rfl <;>
    rcases bit_cases c₂ with rfl | rfl <;>
    rcases bit_cases a with rfl | rfl <;>
    simp only [phase4T, bitPhaseT, bitPhaseTInv, bitSign, bitPhaseI,
      one_add_one_zmod2, add_zero, zero_add, mul_zero, mul_one,
      one_ne_zero, ↓reduceIte] <;>
    (ring_nf; simp only [omega8_sq, omega8_pow_four, Complex.I_sq, Complex.I_mul_I]; try ring1)

theorem tempAnd_Combine (c₁ c₂ : ZMod 2) (ψ₀ ψ₁ : Fin (2 ^ n) → ℂ) :
    sqrtHalf •
        (phase4T c₁ c₂ 0 • (sqrtHalf • (ψ₀ + bitPhaseI 1 • ψ₁)) +
          phase4T c₁ c₂ 1 • (sqrtHalf • (ψ₀ + bitSign 1 • bitPhaseI 1 • ψ₁))) =
      if c₁ * c₂ = 0 then ψ₀ else ψ₁ := by
  rw [phase4T_eq c₁ c₂ 0, phase4T_eq c₁ c₂ 1]
  rcases bit_cases (c₁ * c₂) with h | h <;>
    simp only [h, bitPhaseI, bitSign, one_ne_zero, ↓reduceIte,
      smul_add, smul_smul] <;>
    match_scalars <;>
    first
      | ring1
      | (ring_nf; simp only [sqrtHalf_sq, Complex.I_sq]; ring1)

theorem cz_Combine (c₁ c₂ : ZMod 2) (ψ₀ ψ₁ : Fin (2 ^ n) → ℂ) :
    sqrtHalf •
        (sqrtHalf • (ψ₀ + bitSign c₁ • ψ₁) +
          bitSign c₂ • (sqrtHalf • (ψ₀ + bitSign (1 + c₁) • ψ₁))) =
      bitSign (c₁ * c₂) • (if c₂ = 0 then ψ₀ else ψ₁) := by
  rcases bit_cases c₁ with rfl | rfl <;>
    rcases bit_cases c₂ with rfl | rfl <;>
    simp only [bitSign, one_add_one_zmod2, add_zero, mul_zero, mul_one,
      one_ne_zero, ↓reduceIte, smul_add, smul_smul] <;>
    match_scalars <;>
    first
      | ring1
      | (ring_nf; simp only [sqrtHalf_sq]; ring1)

theorem jonesPhaseStep_mulVec_ket
    (c₁ c₂ anc : Wire n) (h₁a : c₁ ≠ anc) (h₂a : c₂ ≠ anc)
    (rest : Circuit n) (β : BitAssignment n) :
    (Circuit.T anc ;;ᶜ
      Circuit.CNOT c₂ anc h₂a ;;ᶜ
      (Circuit.T anc).inverse ;;ᶜ
      Circuit.CNOT c₁ anc h₁a ;;ᶜ
      Circuit.T anc ;;ᶜ
      Circuit.CNOT c₂ anc h₂a ;;ᶜ
      (Circuit.T anc).inverse ;;ᶜ
      Circuit.CNOT c₁ anc h₁a ;;ᶜ
      rest).eval.1 *ᵥ ket β =
      phase4T (β c₁) (β c₂) (β anc) • rest.eval.1 *ᵥ ket β := by
  have hadd1 (x y : ZMod 2) : x + y + y = x := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hadd2 (x y z : ZMod 2) : x + y + z + y = x + z := by
    calc x + y + z + y = x + z + (y + y) := by ring
      _ = x + z := by rw [CharTwo.add_self_eq_zero, add_zero]
  simp only [eval_seq_mulVec, ket_T, ket_T_inv, ket_CNOT, Matrix.mulVec_smul,
    Function.update_self, Function.update_of_ne h₁a, Function.update_of_ne h₂a,
    Function.update_idem, hadd2, hadd1, Function.update_eq_self, smul_smul]
  congr 1
  rw [phase4T]
  ring

theorem andCompute_mulVec_ket_of_zero
    (control₁ control₂ ancilla : Wire n)
    (h₁a : control₁ ≠ ancilla) (h₂a : control₂ ≠ ancilla)
    (β : BitAssignment n) (hanc : β ancilla = 0) :
    (Circuit.andCompute control₁ control₂ ancilla h₁a h₂a).eval.1 *ᵥ ket β =
      ket (Function.update β ancilla (β control₁ * β control₂)) := by
  have hanc_sign : bitSign (β ancilla) = 1 := by simp [hanc, bitSign]
  rw [Circuit.andCompute, eval_seq_mulVec, ket_H, hanc_sign, one_smul]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add,
    jonesPhaseStep_mulVec_ket, Function.update_self,
    Function.update_of_ne h₁a, Function.update_of_ne h₂a]
  simp only [eval_seq_mulVec, ket_H, Function.update_self, Function.update_idem,
    Matrix.mulVec_smul, Matrix.mulVec_add, ket_S]
  have h0 : bitPhaseI 0 = 1 := rfl
  have hs0 : bitSign 0 = 1 := rfl
  rw [h0, hs0, one_smul, one_smul, tempAnd_Combine]
  rcases bit_cases (β control₁ * β control₂) with h | h <;> simp [h]

end KetCopy

/-! ## ZMod 2 helpers -/

theorem z2_aa : ∀ x y : ZMod 2, x + y + y = x := by decide

/-! ## Bit-level permutations as unitaries -/

/-- The unitary with basis action `|β⟩ ↦ |g β⟩` for a permutation `g` of bit assignments. -/
noncomputable def gU (g : Equiv.Perm (BitAssignment n)) : Unitary (2 ^ n) :=
  permutationUnitary ((basisBits n).symm.permCongr g)

theorem gU_ket (g : Equiv.Perm (BitAssignment n)) (β : BitAssignment n) :
    (gU g).1 *ᵥ ket β = ket (g β) := by
  simp only [gU, ket, basisState]
  rw [permutationUnitary_mulVec_single]
  simp [Equiv.permCongr_apply]

theorem gU_refl : gU (Equiv.refl (BitAssignment n)) = 1 := by
  apply Subtype.ext
  apply matrix_ext_ket
  intro β
  rw [gU_ket]
  exact (Matrix.one_mulVec _).symm

theorem gU_trans (g₁ g₂ : Equiv.Perm (BitAssignment n)) :
    gU (g₁.trans g₂) = gU g₂ * gU g₁ := by
  apply Subtype.ext
  apply matrix_ext_ket
  intro β
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, gU_ket, gU_ket, gU_ket, Equiv.trans_apply]

theorem gU_mul_star (g : Equiv.Perm (BitAssignment n)) : (gU g).1 * (gU g).1ᴴ = 1 :=
  congrArg Subtype.val (Unitary.mul_star_self (gU g))

theorem gU_star_mul (g : Equiv.Perm (BitAssignment n)) : (gU g).1ᴴ * (gU g).1 = 1 :=
  congrArg Subtype.val (Unitary.star_mul_self (gU g))

/-! ## Diagonal projectors onto sets of basis states -/

open Classical in
/-- Diagonal projector onto the basis states whose bits satisfy `S`. -/
noncomputable def proj (S : BitAssignment n → Prop) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i ↦ if S (basisBits n i) then 1 else 0

open Classical in
theorem proj_ket (S : BitAssignment n → Prop) (β : BitAssignment n) :
    proj S *ᵥ ket β = if S β then ket β else 0 := by
  have h : proj S *ᵥ ket β = (if S β then (1 : ℂ) else 0) • ket β := by
    funext x
    simp only [proj, Matrix.mulVec_diagonal, ket, basisState, Pi.single_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hx : x = (basisBits n).symm β
    · subst hx
      simp
    · simp [hx]
  rw [h]
  by_cases hS : S β <;> simp [hS]

theorem proj_conjTranspose (S : BitAssignment n → Prop) : (proj S)ᴴ = proj S := by
  rw [proj, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem proj_mul_of_imp {S S' : BitAssignment n → Prop} (h : ∀ β, S β → S' β) :
    proj S' * proj S = proj S := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, proj_ket]
  by_cases hS : S β
  · rw [if_pos hS, proj_ket, if_pos (h β hS)]
  · rw [if_neg hS, Matrix.mulVec_zero]

theorem mul_proj_of_imp {S S' : BitAssignment n → Prop} (h : ∀ β, S β → S' β) :
    proj S * proj S' = proj S := by
  have := congrArg Matrix.conjTranspose (proj_mul_of_imp h)
  rwa [Matrix.conjTranspose_mul, proj_conjTranspose, proj_conjTranspose] at this

theorem gU_proj (g : Equiv.Perm (BitAssignment n)) (S : BitAssignment n → Prop) :
    (gU g).1 * proj S = proj (fun γ ↦ S (g.symm γ)) * (gU g).1 := by
  apply matrix_ext_ket
  intro β
  simp only [← Matrix.mulVec_mulVec, proj_ket, gU_ket, Equiv.symm_apply_apply]
  by_cases hS : S β
  · simp only [hS, ↓reduceIte, gU_ket, Equiv.symm_apply_apply]
  · simp only [hS, ↓reduceIte, Matrix.mulVec_zero, Equiv.symm_apply_apply]

/-! ## Assertions supported on a set of basis states -/

/-- Every branch of `Θ` is supported on the basis states satisfying `S`. -/
def Supp {State : Type*} (Θ : CQAssertion State (2 ^ n)) (S : BitAssignment n → Prop) : Prop :=
  ∀ σ, proj S * (Θ σ).1.mat * proj S = (Θ σ).1.mat

theorem cq_ext {State : Type*} {Θ₁ Θ₂ : CQAssertion State (2 ^ n)}
    (h : ∀ σ, (Θ₁ σ).1.mat = (Θ₂ σ).1.mat) : Θ₁ = Θ₂ := by
  funext σ
  apply Subtype.ext
  exact HermitianMat.ext (h σ)

theorem supp_mono {State : Type*} {Θ : CQAssertion State (2 ^ n)} {S S' : BitAssignment n → Prop}
    (h : Supp Θ S) (hSS : ∀ β, S β → S' β) : Supp Θ S' := by
  intro σ
  rw [← h σ]
  have h1 : proj S' * proj S = proj S := proj_mul_of_imp hSS
  have h2 : proj S * proj S' = proj S := mul_proj_of_imp hSS
  calc proj S' * (proj S * (Θ σ).1.mat * proj S) * proj S'
      = (proj S' * proj S) * (Θ σ).1.mat * (proj S * proj S') := by
        simp only [Matrix.mul_assoc]
    _ = proj S * (Θ σ).1.mat * proj S := by rw [h1, h2]

theorem supp_qAssign {State : Type*} {Θ : CQAssertion State (2 ^ n)} {S : BitAssignment n → Prop}
    (g : Equiv.Perm (BitAssignment n)) (h : Supp Θ S) :
    Supp (Θ.qAssign (gU g)) (fun β ↦ S (g β)) := by
  intro σ
  have hc : (gU g).1 * proj (fun β ↦ S (g β)) = proj S * (gU g).1 := by
    rw [gU_proj]
    simp only [Equiv.apply_symm_apply]
  have hc' : proj (fun β ↦ S (g β)) * (gU g).1ᴴ = (gU g).1ᴴ * proj S := by
    have := congrArg Matrix.conjTranspose hc
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, proj_conjTranspose,
      proj_conjTranspose] at this
  rw [CQAssertion.qAssign_apply_mat]
  calc proj (fun β ↦ S (g β)) * ((gU g).1ᴴ * (Θ σ).1.mat * (gU g).1) * proj (fun β ↦ S (g β))
      = (proj (fun β ↦ S (g β)) * (gU g).1ᴴ) * (Θ σ).1.mat *
          ((gU g).1 * proj (fun β ↦ S (g β))) := by
        simp only [Matrix.mul_assoc]
    _ = (gU g).1ᴴ * (proj S * (Θ σ).1.mat * proj S) * (gU g).1 := by
        rw [hc, hc']
        simp only [Matrix.mul_assoc]
    _ = (gU g).1ᴴ * (Θ σ).1.mat * (gU g).1 := by rw [h σ]

/-- `Θ` does not depend on the measurement variable `v`. -/
def VI {Var : Type} [DecidableEq Var] (v : Var) (Θ : CQAssertion (Store Var) (2 ^ n)) : Prop :=
  ∀ σ val, Θ (Function.update σ v val) = Θ σ

theorem vi_qAssign {Var : Type} [DecidableEq Var] {v : Var} {Θ : CQAssertion (Store Var) (2 ^ n)}
    (U : Unitary (2 ^ n)) (h : VI v Θ) : VI v (Θ.qAssign U) := by
  intro σ val
  simp only [CQAssertion.qAssign_apply, h σ val]

/-- Matrix lemma: conjugation by `C` and by `T` agree on matrices supported on `P`
when `Cᴴ P = Tᴴ P`. -/
theorem conj_eq_of_mul_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C T M P : Matrix ι ι ℂ) (hM : P * M * P = M) (h : Cᴴ * P = Tᴴ * P) (hP : Pᴴ = P) :
    Cᴴ * M * C = Tᴴ * M * T := by
  have h' : P * C = P * T := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hP] at this
  calc Cᴴ * M * C = Cᴴ * (P * M * P) * C := by rw [hM]
    _ = (Cᴴ * P) * M * (P * C) := by simp only [Matrix.mul_assoc]
    _ = (Tᴴ * P) * M * (P * T) := by rw [h, h']
    _ = Tᴴ * (P * M * P) * T := by simp only [Matrix.mul_assoc]
    _ = Tᴴ * M * T := by rw [hM]

/-- Matrix lemma behind the temporary-AND step. -/
theorem andC_key {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C T P0 PA PS : Matrix ι ι ℂ)
    (hCu : Cᴴ * C = 1) (hTu1 : Tᴴ * T = 1) (hTu2 : T * Tᴴ = 1)
    (hCP : C * P0 = T * P0) (hTP : T * P0 = PA * T) (hAS : PA * PS = PS) :
    Cᴴ * PS = Tᴴ * PS := by
  have h1 : Cᴴ * PA = P0 * Tᴴ :=
    calc Cᴴ * PA = Cᴴ * PA * (T * Tᴴ) := by rw [hTu2, Matrix.mul_one]
      _ = Cᴴ * (PA * T) * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = Cᴴ * (C * P0) * Tᴴ := by rw [← hTP, ← hCP]
      _ = (Cᴴ * C) * P0 * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = P0 * Tᴴ := by rw [hCu, Matrix.one_mul]
  have h2 : Tᴴ * PA = P0 * Tᴴ :=
    calc Tᴴ * PA = Tᴴ * PA * (T * Tᴴ) := by rw [hTu2, Matrix.mul_one]
      _ = Tᴴ * (PA * T) * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = Tᴴ * (T * P0) * Tᴴ := by rw [← hTP]
      _ = (Tᴴ * T) * P0 * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = P0 * Tᴴ := by rw [hTu1, Matrix.one_mul]
  calc Cᴴ * PS = Cᴴ * (PA * PS) := by rw [hAS]
    _ = (Cᴴ * PA) * PS := by rw [Matrix.mul_assoc]
    _ = (Tᴴ * PA) * PS := by rw [h1, h2]
    _ = Tᴴ * (PA * PS) := by rw [Matrix.mul_assoc]
    _ = Tᴴ * PS := by rw [hAS]

/-! ## The basic bit permutations -/

/-- `X q` on bits. -/
def xF (q : Wire n) (β : BitAssignment n) : BitAssignment n := Function.update β q (β q + 1)

/-- `CNOT c t` on bits (identity when `c = t`, so that it is always an involution). -/
def cnotF (c t : Wire n) (β : BitAssignment n) : BitAssignment n :=
  if c ≠ t then Function.update β t (β t + β c) else β

/-- `TOFF c₁ c₂ a` on bits (identity unless the three wires are distinct). -/
def toffF (c₁ c₂ a : Wire n) (β : BitAssignment n) : BitAssignment n :=
  if c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then Function.update β a (β a + β c₁ * β c₂) else β

theorem xF_invol (q : Wire n) : Function.Involutive (xF q) := by
  intro β
  simp only [xF, Function.update_self, Function.update_idem, z2_aa, Function.update_eq_self]

theorem cnotF_invol (c t : Wire n) : Function.Involutive (cnotF c t) := by
  intro β
  by_cases h : c ≠ t
  · simp only [cnotF, if_pos h, Function.update_self, Function.update_of_ne h,
      Function.update_idem, z2_aa, Function.update_eq_self]
  · simp only [cnotF, if_neg h]

theorem toffF_invol (c₁ c₂ a : Wire n) : Function.Involutive (toffF c₁ c₂ a) := by
  intro β
  by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
  · simp only [toffF, if_pos h, Function.update_self, Function.update_of_ne h.2.1,
      Function.update_of_ne h.2.2, Function.update_idem, z2_aa, Function.update_eq_self]
  · simp only [toffF, if_neg h]

/-- `X q` as a permutation of bit assignments. -/
def xPerm (q : Wire n) : Equiv.Perm (BitAssignment n) := (xF_invol q).toPerm
/-- `CNOT c t` as a permutation of bit assignments. -/
def cnotPerm (c t : Wire n) : Equiv.Perm (BitAssignment n) := (cnotF_invol c t).toPerm
/-- `TOFF c₁ c₂ a` as a permutation of bit assignments. -/
def toffPerm (c₁ c₂ a : Wire n) : Equiv.Perm (BitAssignment n) := (toffF_invol c₁ c₂ a).toPerm

@[simp] theorem xPerm_apply (q : Wire n) (β : BitAssignment n) :
    xPerm q β = Function.update β q (β q + 1) := rfl
@[simp] theorem xPerm_symm_apply (q : Wire n) (β : BitAssignment n) :
    (xPerm q).symm β = Function.update β q (β q + 1) := rfl

theorem cnotPerm_apply_of_ne {c t : Wire n} (h : c ≠ t) (β : BitAssignment n) :
    cnotPerm c t β = Function.update β t (β t + β c) := if_pos h
theorem cnotPerm_apply_of_eq {c t : Wire n} (h : ¬ c ≠ t) (β : BitAssignment n) :
    cnotPerm c t β = β := if_neg h
theorem cnotPerm_symm (c t : Wire n) (β : BitAssignment n) :
    (cnotPerm c t).symm β = cnotPerm c t β := rfl

theorem toffPerm_apply_of_ne {c₁ c₂ a : Wire n} (h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a)
    (β : BitAssignment n) :
    toffPerm c₁ c₂ a β = Function.update β a (β a + β c₁ * β c₂) := if_pos h
theorem toffPerm_apply_of_not {c₁ c₂ a : Wire n} (h : ¬ (c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a))
    (β : BitAssignment n) : toffPerm c₁ c₂ a β = β := if_neg h
theorem toffPerm_symm (c₁ c₂ a : Wire n) (β : BitAssignment n) :
    (toffPerm c₁ c₂ a).symm β = toffPerm c₁ c₂ a β := rfl

theorem eval_X (q : Wire n) : (Circuit.X q).eval = gU (xPerm q) := by
  apply Subtype.ext
  apply matrix_ext_ket
  intro β
  rw [ket_X, gU_ket, xPerm_apply]

theorem eval_CNOT (c t : Wire n) (h : c ≠ t) : (Circuit.CNOT c t h).eval = gU (cnotPerm c t) := by
  apply Subtype.ext
  apply matrix_ext_ket
  intro β
  rw [ket_CNOT, gU_ket, cnotPerm_apply_of_ne h]

theorem eval_TOFF (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a) :
    (Circuit.TOFF c₁ c₂ a h₁₂ h₁a h₂a).eval = gU (toffPerm c₁ c₂ a) := by
  apply Subtype.ext
  apply matrix_ext_ket
  intro β
  rw [ket_TOFF, gU_ket, toffPerm_apply_of_ne ⟨h₁₂, h₁a, h₂a⟩]

theorem singleton_proj_eq (a : Wire n) :
    (QRegister.singleton a).basisOutcomeProjector 0 = proj (fun β ↦ β a = 0) := by
  apply matrix_ext_ket
  intro β
  rw [ket_projector_zero, proj_ket]
  by_cases h : β a = 0 <;> simp [h]

/-! ## Soundness judgement -/

section Sound

variable {Var : Type} [DecidableEq Var]

/-- Forward soundness of a dynamic circuit `P` against a bit permutation `g` on the valid inputs
`S`: for every postcondition `Θ` that ignores `v` and is supported on `g(S)`,
`Θ.qAssign (gU g) ≤ wp P Θ`. -/
def SoundF (v : Var) (P : DynamicCircuit Var n) (S : BitAssignment n → Prop)
    (g : Equiv.Perm (BitAssignment n)) : Prop :=
  ∀ Θ : CQAssertion (Store Var) (2 ^ n), VI v Θ → Supp Θ (fun γ ↦ S (g.symm γ)) →
    Θ.qAssign (gU g) ≤ wp P.compile Θ

theorem sound_weaken {v : Var} {P : DynamicCircuit Var n} {S S' : BitAssignment n → Prop}
    {g : Equiv.Perm (BitAssignment n)} (h : SoundF v P S g) (hSS : ∀ β, S' β → S β) :
    SoundF v P S' g :=
  fun Θ hv hs ↦ h Θ hv (supp_mono hs fun γ hγ ↦ hSS _ hγ)

theorem sound_seq {v : Var} {P₁ P₂ : DynamicCircuit Var n} {S₁ S₂ : BitAssignment n → Prop}
    {g₁ g₂ : Equiv.Perm (BitAssignment n)}
    (h₁ : SoundF v P₁ S₁ g₁) (h₂ : SoundF v P₂ S₂ g₂) (h12 : ∀ β, S₁ β → S₂ (g₁ β)) :
    SoundF v (.seq P₁ P₂) S₁ (g₁.trans g₂) := by
  intro Θ hv hs
  have hs₂ : Supp Θ (fun γ ↦ S₂ (g₂.symm γ)) := by
    refine supp_mono hs fun γ hγ ↦ ?_
    have := h12 _ hγ
    simpa using this
  have hs₁ : Supp (Θ.qAssign (gU g₂)) (fun γ ↦ S₁ (g₁.symm γ)) := by
    refine supp_mono (supp_qAssign g₂ hs) fun γ hγ ↦ ?_
    simpa using hγ
  calc Θ.qAssign (gU (g₁.trans g₂)) = (Θ.qAssign (gU g₂)).qAssign (gU g₁) := by
        rw [CQAssertion.qAssign_qAssign, gU_trans]
    _ ≤ wp P₁.compile (Θ.qAssign (gU g₂)) := h₁ _ (vi_qAssign _ hv) hs₁
    _ ≤ wp P₁.compile (wp P₂.compile Θ) := wp_mono _ (h₂ Θ hv hs₂)
    _ = wp (DynamicCircuit.seq P₁ P₂).compile Θ := rfl

theorem sound_circuit (v : Var) (c : Circuit n) (S : BitAssignment n → Prop)
    (g : Equiv.Perm (BitAssignment n)) (hc : c.eval = gU g) :
    SoundF v (.circuit c) S g := by
  intro Θ _ _
  exact le_of_eq (by rw [DynamicCircuit.compile_circuit, DynamicCircuit.wp_circuit_compile, hc])

theorem sound_identity (v : Var) (S : BitAssignment n → Prop) (g : Equiv.Perm (BitAssignment n))
    (hg : ∀ β, g β = β) : SoundF v (DynamicCircuit.identity) S g := by
  have hge : g = Equiv.refl _ := Equiv.ext hg
  subst hge
  exact sound_circuit v .identity S _ (by rw [gU_refl, Circuit.eval_identity])

theorem sound_andC (v : Var) (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
    (S : BitAssignment n → Prop) (hS : ∀ β, S β → β a = 0) :
    SoundF v (DynamicCircuit.andCompute c₁ c₂ a h₁a h₂a) S (toffPerm c₁ c₂ a) := by
  intro Θ _ hs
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

theorem sound_andU (v : Var) (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
    (S : BitAssignment n → Prop) (hS : ∀ β, S β → β a = β c₁ * β c₂) :
    SoundF v (DynamicCircuit.andUncompute v c₁ c₂ a h₁₂) S (toffPerm c₁ c₂ a) := by
  intro Θ hv hs
  have hlib := DynamicCircuit.qAssign_toffoli_clean_post_le_wp_andUncompute_of_update_eq
    v c₁ c₂ a h₁₂ h₁a h₂a Θ hv
  have hsa : Supp Θ (fun β ↦ β a = 0) := by
    refine supp_mono hs fun γ hγ ↦ ?_
    have h1 := hS _ hγ
    rw [toffPerm_symm, toffPerm_apply_of_ne ⟨h₁₂, h₁a, h₂a⟩, Function.update_self,
      Function.update_of_ne h₁a, Function.update_of_ne h₂a] at h1
    calc γ a = γ a + γ c₁ * γ c₂ + γ c₁ * γ c₂ := (z2_aa _ _).symm
      _ = γ c₁ * γ c₂ + γ c₁ * γ c₂ := by rw [h1]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hres : Θ.restrictToZeroAncilla (QRegister.singleton a) = Θ := by
    apply cq_ext
    intro σ
    rw [restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat, singleton_proj_eq,
      proj_conjTranspose]
    exact hsa σ
  rw [hres, eval_TOFF] at hlib
  exact hlib

end Sound

/-! ## A tiny classical DSL compiled to dynamic circuits -/

/-- Classical reversible programs over wires of an `n`-qubit machine. -/
inductive RProg (n : ℕ) : Type where
  | skip : RProg n
  | x : Wire n → RProg n
  | cnot : Wire n → Wire n → RProg n
  | andC : Wire n → Wire n → Wire n → RProg n
  | andU : Wire n → Wire n → Wire n → RProg n
  | seq : RProg n → RProg n → RProg n

namespace RProg

variable {Var : Type}

/-- Compile to a dynamic circuit. Degenerate gates (repeated wires) compile to the identity. -/
def toDyn (v : Var) : RProg n → DynamicCircuit Var n
  | .skip => .identity
  | .x q => .circuit (Circuit.X q)
  | .cnot c t => if h : c ≠ t then .circuit (Circuit.CNOT c t h) else .identity
  | .andC c₁ c₂ a =>
      if h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then DynamicCircuit.andCompute c₁ c₂ a h.2.1 h.2.2
      else .identity
  | .andU c₁ c₂ a =>
      if h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then DynamicCircuit.andUncompute v c₁ c₂ a h.1
      else .identity
  | .seq p q => .seq (toDyn v p) (toDyn v q)

/-- Bit-level action. -/
def perm : RProg n → Equiv.Perm (BitAssignment n)
  | .skip => Equiv.refl _
  | .x q => xPerm q
  | .cnot c t => cnotPerm c t
  | .andC c₁ c₂ a => toffPerm c₁ c₂ a
  | .andU c₁ c₂ a => toffPerm c₁ c₂ a
  | .seq p q => (perm p).trans (perm q)

/-- Side conditions met along the classical run: the AND target is clean before `andC`, and holds
the AND of its controls before `andU`. -/
def Valid : RProg n → BitAssignment n → Prop
  | .skip, _ => True
  | .x _, _ => True
  | .cnot _ _, _ => True
  | .andC _ _ a, β => β a = 0
  | .andU c₁ c₂ a, β => β a = β c₁ * β c₂
  | .seq p q, β => Valid p β ∧ Valid q (perm p β)

/-- Number of `T` gates contributed (4 per non-degenerate `andC`). -/
def nT : RProg n → ℕ
  | .skip => 0
  | .x _ => 0
  | .cnot _ _ => 0
  | .andC c₁ c₂ a => if c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a then 4 else 0
  | .andU _ _ _ => 0
  | .seq p q => nT p + nT q

variable [DecidableEq Var]

/-- **Soundness of the classical DSL.** -/
theorem sound (v : Var) : ∀ P : RProg n, SoundF v (P.toDyn v) P.Valid P.perm
  | .skip => sound_identity v _ _ fun _ ↦ rfl
  | .x q => sound_circuit v _ _ _ (eval_X q)
  | .cnot c t => by
      by_cases h : c ≠ t
      · simp only [toDyn, dif_pos h]
        exact sound_circuit v _ _ _ (eval_CNOT c t h)
      · simp only [toDyn, dif_neg h]
        exact sound_identity v _ _ fun β ↦ cnotPerm_apply_of_eq h β
  | .andC c₁ c₂ a => by
      by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
      · simp only [toDyn, dif_pos h]
        exact sound_andC v c₁ c₂ a h.1 h.2.1 h.2.2 _ fun β hβ ↦ hβ
      · simp only [toDyn, dif_neg h]
        exact sound_identity v _ _ fun β ↦ toffPerm_apply_of_not h β
  | .andU c₁ c₂ a => by
      by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
      · simp only [toDyn, dif_pos h]
        exact sound_andU v c₁ c₂ a h.1 h.2.1 h.2.2 _ fun β hβ ↦ hβ
      · simp only [toDyn, dif_neg h]
        exact sound_identity v _ _ fun β ↦ toffPerm_apply_of_not h β
  | .seq p q =>
      sound_seq (sound_weaken (sound v p) fun _ hβ ↦ hβ.1) (sound v q) fun _ hβ ↦ hβ.2

theorem count_T (v : Var) : ∀ P : RProg n, (P.toDyn v).count PrimitiveGate.T = P.nT
  | .skip => by simp [toDyn, nT]
  | .x q => by simp [toDyn, nT]
  | .cnot c t => by
      by_cases h : c ≠ t <;> simp [toDyn, nT, h]
  | .andC c₁ c₂ a => by
      by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
      · simp only [toDyn, dif_pos h, nT, if_pos h, DynamicCircuit.count_andCompute_t]
      · simp only [toDyn, dif_neg h, nT, if_neg h]
        rfl
  | .andU c₁ c₂ a => by
      by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
      · simp only [toDyn, dif_pos h, nT, DynamicCircuit.count_andUncompute_t]
      · simp only [toDyn, dif_neg h, nT]
        rfl
  | .seq p q => by
      simp only [toDyn, DynamicCircuit.count, nT, count_T v p, count_T v q]

theorem count_TOFF (v : Var) : ∀ P : RProg n, (P.toDyn v).count PrimitiveGate.TOFF = 0
  | .skip => by simp [toDyn]
  | .x q => by simp [toDyn]
  | .cnot c t => by
      by_cases h : c ≠ t <;> simp [toDyn, h]
  | .andC c₁ c₂ a => by
      by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
      · simp only [toDyn, dif_pos h, DynamicCircuit.count_andCompute_toff]
      · simp only [toDyn, dif_neg h]
        rfl
  | .andU c₁ c₂ a => by
      by_cases h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
      · simp only [toDyn, dif_pos h, DynamicCircuit.count_andUncompute_toff]
      · simp only [toDyn, dif_neg h]
        rfl
  | .seq p q => by
      simp only [toDyn, DynamicCircuit.count, count_TOFF v p, count_TOFF v q]

end RProg

/-! ## From soundness to `RealizesCleanSubroutine` -/

/-- All ancilla bits are zero. -/
def Clean {m : ℕ} (rAnc : QRegister m n) (β : BitAssignment n) : Prop := ∀ j, β (rAnc j) = 0

theorem extractIndex_eq_zero_iff {m : ℕ} (rAnc : QRegister m n) (i : Fin (2 ^ n)) :
    rAnc.extractIndex i = 0 ↔ Clean rAnc (basisBits n i) := by
  rw [← (basisBits m).injective.eq_iff, basisBits_zero]
  constructor
  · intro h j
    have := congrFun h j
    simpa using this
  · intro h
    funext j
    simpa using h j

theorem ancProj_eq {m : ℕ} (rAnc : QRegister m n) :
    rAnc.basisOutcomeProjector 0 = proj (Clean rAnc) := by
  apply matrix_ext_ket
  intro β
  rw [proj_ket]
  simp only [ket, basisState]
  rw [QRegister.basisOutcomeProjector_mulVec_single]
  by_cases h : Clean rAnc β
  · rw [if_pos ((extractIndex_eq_zero_iff _ _).2 (by simpa using h)), if_pos h]
  · rw [if_neg (fun h' ↦ h (by simpa using (extractIndex_eq_zero_iff _ _).1 h')), if_neg h]

/-- Matrix identity used in the bridge. -/
theorem final_alg {ι : Type*} [Fintype ι] [DecidableEq ι] (Pc G H A : Matrix ι ι ℂ)
    (hP : Pcᴴ = Pc) (hPG : Pc * G = H * Pc) (hPHP : Pc * H * Pc = H * Pc) :
    Pc * (Hᴴ * (Pc * A * Pc) * H) * Pc = Gᴴ * (Pc * A * Pc) * G := by
  have hHP : (Pc * H * Pc)ᴴ = Pc * Hᴴ * Pc := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, Matrix.mul_assoc]
  have hGP : (Pc * G)ᴴ = Gᴴ * Pc := by
    rw [Matrix.conjTranspose_mul, hP]
  calc Pc * (Hᴴ * (Pc * A * Pc) * H) * Pc = (Pc * Hᴴ * Pc) * A * (Pc * H * Pc) := by
        simp only [Matrix.mul_assoc]
    _ = (Pc * H * Pc)ᴴ * A * (Pc * H * Pc) := by rw [hHP]
    _ = (Pc * G)ᴴ * A * (Pc * G) := by rw [hPHP, hPG]
    _ = Gᴴ * (Pc * A * Pc) * G := by rw [hGP]; simp only [Matrix.mul_assoc]

section Final

variable {Var : Type} [DecidableEq Var]

/-- **Bridge to the library predicate.** If `P` is sound for `g` on clean inputs, and `g` agrees on
clean inputs with a permutation `h` that keeps ancillas clean and whose unitary is the embedded
target unitary, then `P` realizes `U` as a clean subroutine. -/
theorem realizes_of_sound {k m : ℕ} (v : Var) (rT : QRegister k n) (rAnc : QRegister m n)
    (hdisj : rT.DisjointWires rAnc) (U : Unitary (2 ^ k)) (P : DynamicCircuit Var n)
    (g h : Equiv.Perm (BitAssignment n))
    (hU : rT.embedUnitary U = gU h)
    (hS : SoundF v P (Clean rAnc) g)
    (hgh : ∀ β, Clean rAnc β → g β = h β)
    (hh : ∀ β, Clean rAnc β → Clean rAnc (h β)) :
    RealizesCleanSubroutine rT rAnc hdisj U P.compile := by
  intro M
  apply Triple.of_le_wp
  have hgc : ∀ β, Clean rAnc β → Clean rAnc (g β) := by
    intro β hβ
    rw [hgh β hβ]
    exact hh β hβ
  have hgsymm : ∀ γ, Clean rAnc γ → Clean rAnc (g.symm γ) := by
    intro γ hγ
    let f : {β // Clean rAnc β} → {β // Clean rAnc β} := fun β ↦ ⟨g β.1, hgc β.1 β.2⟩
    have hf : Function.Injective f := fun x y hxy ↦
      Subtype.ext (g.injective (congrArg Subtype.val hxy))
    obtain ⟨β, hβ⟩ := Finite.surjective_of_injective hf ⟨γ, hγ⟩
    have : g β.1 = γ := congrArg Subtype.val hβ
    rw [← this, Equiv.symm_apply_apply]
    exact β.2
  have hPP : proj (Clean rAnc) * proj (Clean rAnc) = proj (Clean rAnc) :=
    proj_mul_of_imp fun _ h ↦ h
  have hsupp : Supp (restrictToZeroAncilla (fun (_ : Store Var) ↦ M) rAnc)
      (fun γ ↦ Clean rAnc (g.symm γ)) := by
    refine supp_mono (S := Clean rAnc) ?_ hgsymm
    intro σ
    rw [restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat, ancProj_eq, proj_conjTranspose]
    calc proj (Clean rAnc) * (proj (Clean rAnc) * M.1.mat * proj (Clean rAnc)) * proj (Clean rAnc)
        = (proj (Clean rAnc) * proj (Clean rAnc)) * M.1.mat *
            (proj (Clean rAnc) * proj (Clean rAnc)) := by simp only [Matrix.mul_assoc]
      _ = proj (Clean rAnc) * M.1.mat * proj (Clean rAnc) := by rw [hPP]
  have hsound := hS (restrictToZeroAncilla (fun (_ : Store Var) ↦ M) rAnc) (fun _ _ ↦ rfl) hsupp
  refine le_trans (le_of_eq ?_) hsound
  have hPG : proj (Clean rAnc) * (gU g).1 = (gU h).1 * proj (Clean rAnc) := by
    apply matrix_ext_ket
    intro β
    simp only [← Matrix.mulVec_mulVec, gU_ket, proj_ket]
    by_cases hβ : Clean rAnc β
    · simp only [if_pos (hgc β hβ), if_pos hβ, gU_ket, hgh β hβ]
    · have : ¬ Clean rAnc (g β) := fun hg ↦ hβ (by simpa using hgsymm _ hg)
      simp only [if_neg this, if_neg hβ, Matrix.mulVec_zero]
  have hPHP : proj (Clean rAnc) * (gU h).1 * proj (Clean rAnc) =
      (gU h).1 * proj (Clean rAnc) := by
    apply matrix_ext_ket
    intro β
    simp only [← Matrix.mulVec_mulVec, proj_ket]
    by_cases hβ : Clean rAnc β
    · simp only [if_pos hβ, gU_ket, proj_ket, if_pos (hh β hβ)]
    · simp only [if_neg hβ, Matrix.mulVec_zero]
  apply cq_ext
  intro σ
  rw [restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat, CQAssertion.qAssign_apply_mat,
    CQAssertion.qAssign_apply_mat, restrictToZeroAncilla_coe, HermitianMat.conj_apply_mat, hU,
    ancProj_eq, proj_conjTranspose]
  exact final_alg _ _ _ _ (proj_conjTranspose _) hPG hPHP

end Final

end A5Q.Lk
