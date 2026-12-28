/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Helper lemmas on basis maps, sign diagonals and clean realizations.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Debt

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof

open LP1Spec

variable {n : ℕ} {Var : Type} [DecidableEq Var]

/-! ## Copies from `LP1Spec/Examples.lean` -/

open Classical in
theorem basisMap_ket' (S : BitAssignment n → Prop) (g : BitAssignment n → BitAssignment n)
    (β : BitAssignment n) :
    basisMap S g *ᵥ ket β = if S β then ket (g β) else 0 := by
  rw [ket, basisState, Matrix.mulVec_single_one]
  funext i
  show basisMap S g i ((basisBits n).symm β) = _
  simp only [basisMap, Equiv.apply_symm_apply]
  by_cases hS : S β
  · simp only [hS, true_and, if_true, ket, basisState, Pi.single_apply]
    by_cases hi : i = (basisBits n).symm (g β)
    · subst hi; simp
    · have : g β ≠ basisBits n i := fun h ↦ hi (by rw [h, Equiv.symm_apply_apply])
      simp [hi, this]
  · simp [hS]

theorem signDiag_ket' (f : BitAssignment n → ZMod 2) (β : BitAssignment n) :
    signDiag f *ᵥ ket β = bitSign (f β) • ket β := by
  funext x
  simp only [signDiag, Matrix.mulVec_diagonal, ket, basisState, Pi.single_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hx : x = (basisBits n).symm β
  · subst hx; simp
  · simp [hx]

theorem signDiag_zero' :
    signDiag (fun _ ↦ (0 : ZMod 2)) = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  rw [signDiag, ← Matrix.diagonal_one]
  congr 1

theorem withDebt_noDebt' (Θ : CQAssertion (Store Var) (2 ^ n)) :
    withDebt (noDebt : Debt Var n) Θ = Θ := by
  funext σ
  apply Subtype.ext
  apply HermitianMat.ext
  simp only [withDebt, Observable.conj_coe, conj_apply_mat]
  rw [show signDiag ((noDebt : Debt Var n) σ) = 1 from signDiag_zero']
  simp

theorem basisMap_eq_gU_proj' (S : BitAssignment n → Prop) (g : Equiv.Perm (BitAssignment n)) :
    basisMap S g = (gU g).1 * proj S := by
  classical
  apply matrix_ext_ket
  intro β
  rw [basisMap_ket', ← Matrix.mulVec_mulVec, proj_ket]
  by_cases hS : S β
  · rw [if_pos hS, if_pos hS, gU_ket]
  · rw [if_neg hS, if_neg hS, Matrix.mulVec_zero]

theorem realizesCleanOn_of_soundF' {v : Var} {P : DynamicCircuit Var n}
    {S : BitAssignment n → Prop} {g : Equiv.Perm (BitAssignment n)} (h : SoundF v P S g) :
    RealizesCleanOn P S g (fun w ↦ w = v) := by
  intro Θ hΘ hs σ
  rw [withDebt_noDebt']
  have hvi : VI v Θ := fun σ val ↦ hΘ σ v val rfl
  have hs' : Supp Θ (fun γ ↦ S (g.symm γ)) := by
    refine supp_mono hs fun γ ⟨β, hβ, hgβ⟩ ↦ ?_
    rw [← hgβ, Equiv.symm_apply_apply]; exact hβ
  have hle := h Θ hvi hs' σ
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
    rw [show signDiag ((noDebt : Debt Var n) σ) = 1 from signDiag_zero', Matrix.one_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, proj_conjTranspose]
    conv_rhs => rw [← hp]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact hle

/-! ## New helper lemmas -/

theorem signDiag_conjTranspose' (f : BitAssignment n → ZMod 2) : (signDiag f)ᴴ = signDiag f := by
  rw [signDiag, Matrix.diagonal_conjTranspose]
  congr 1; funext i
  rcases bit_cases (f (basisBits n i)) with hb | hb <;> simp [hb, bitSign]

theorem signDiag_add' (a b : BitAssignment n → ZMod 2) :
    signDiag (fun β ↦ a β + b β) = signDiag a * signDiag b := by
  simp only [signDiag, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rcases bit_cases (a (basisBits n i)) with h1 | h1 <;>
    rcases bit_cases (b (basisBits n i)) with h2 | h2 <;>
    simp [h1, h2, bitSign, one_add_one_zmod2]

/-- A judgment with fewer written variables implies the one with more. -/
theorem realizesWithDebt_mono_wr {P : DynamicCircuit Var n} {S : BitAssignment n → Prop}
    {g : BitAssignment n → BitAssignment n} {W W' : Var → Prop} {φin φout : Debt Var n}
    (h : RealizesWithDebt P S g W φin φout) (hW : ∀ v, W v → W' v) :
    RealizesWithDebt P S g W' φin φout :=
  fun Θ hΘ hs σ ↦ h Θ (fun σ' v val hv ↦ hΘ σ' v val (hW v hv)) hs σ

theorem eval_Z_eq_signDiag (q : Wire n) : (Circuit.Z q).eval.1 = signDiag (fun γ ↦ γ q) := by
  apply matrix_ext_ket; intro β; rw [ket_Z, signDiag_ket']

/-- A store-controlled `Z` pays the debt `[σ v = 1] · γ q` (and passes any other debt). -/
theorem qIfZ_realizes (v : ℕ) (q : Wire n) (ψ : Debt ℕ n) :
    RealizesWithDebt
      (.qIf (fun σ ↦ σ v = 1) (.circuit (Circuit.Z q)) .identity : DynamicCircuit ℕ n)
      (fun _ ↦ True) id (fun _ ↦ False)
      (fun σ γ ↦ (if σ v = 1 then 1 else 0) * γ q + ψ σ γ) ψ := by
  intro Θ _ _ σ
  have hM : basisMap (fun _ : BitAssignment n ↦ True) id = 1 := by
    classical
    apply matrix_ext_ket; intro β; rw [basisMap_ket', if_pos trivial, Matrix.one_mulVec]; rfl
  rw [hM, Matrix.conjTranspose_one, Matrix.mul_one]
  apply le_of_eq
  apply HermitianMat.ext
  simp only [DynamicCircuit.compile_qIf, wp_qIf, DynamicCircuit.compile_identity]
  by_cases hv : σ v = 1
  · simp only [hv, if_true, one_mul, DynamicCircuit.compile_circuit, DynamicCircuit.wp_circuit_compile,
      CQAssertion.qAssign_apply_mat, withDebt, Observable.conj_coe, HermitianMat.conj_apply_mat,
      eval_Z_eq_signDiag, signDiag_add', Matrix.conjTranspose_mul, signDiag_conjTranspose',
      Matrix.mul_assoc]
  · simp only [hv, if_false, zero_mul, zero_add, wp_skip, withDebt, Observable.conj_coe,
      HermitianMat.conj_apply_mat]

/-- Bits of a little-endian sum. -/
theorem sum_testBit : ∀ (k : ℕ) (b : Fin k → ZMod 2) (j : ℕ),
    (∑ i : Fin k, (b i).val * 2 ^ (i : ℕ)).testBit j =
      if h : j < k then decide (b ⟨j, h⟩ = 1) else false := by
  intro k
  induction k with
  | zero => intro b j; simp
  | succ k ih =>
    intro b j
    rw [Fin.sum_univ_succ]
    have e1 : ∑ i : Fin k, (b i.succ).val * 2 ^ ((i.succ : Fin (k + 1)) : ℕ) =
          2 * ∑ i : Fin k, (b i.succ).val * 2 ^ (i : ℕ) := by
      rw [Finset.mul_sum]; congr 1; funext i; simp only [Fin.val_succ, pow_succ]; ring
    rw [e1]
    have h0 : (b 0).val < 2 := ZMod.val_lt _
    simp only [Fin.val_zero, _root_.pow_zero, mul_one]
    rcases j with _ | j
    · rw [Nat.testBit_zero, dif_pos (Nat.succ_pos k)]
      have hm : ((b 0).val + 2 * ∑ i : Fin k, (b i.succ).val * 2 ^ (i : ℕ)) % 2 = (b 0).val := by
        omega
      rw [hm]
      rcases bit_cases (b 0) with hb | hb
      · have : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
        rw [this, hb]; decide
      · have : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
        rw [this, hb]; decide
    · rw [Nat.testBit_succ]
      have hd : ((b 0).val + 2 * ∑ i : Fin k, (b i.succ).val * 2 ^ (i : ℕ)) / 2 =
          ∑ i : Fin k, (b i.succ).val * 2 ^ (i : ℕ) := by omega
      rw [hd, ih (fun i ↦ b i.succ) j]
      by_cases hj : j < k
      · rw [dif_pos hj, dif_pos (by omega)]; rfl
      · rw [dif_neg hj, dif_neg (by omega)]

theorem sum_lt : ∀ (k : ℕ) (b : Fin k → ZMod 2), (∑ i : Fin k, (b i).val * 2 ^ (i : ℕ)) < 2 ^ k := by
  intro k b
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [sum_testBit, dif_neg (by omega)]

/-- `if t then 1 else 0` over `ZMod 2` recovers a bit from its `decide`. -/
theorem ite_decide_eq (x : ZMod 2) : (if decide (x = 1) = true then (1 : ZMod 2) else 0) = x := by
  rcases bit_cases x with h | h <;> simp [h]

/-! ## Classical CNOT lists -/

/-- A list of CNOTs (control, target) as an `RProg`. -/
def rseqC : List (Wire n × Wire n) → RProg n
  | [] => .skip
  | p :: l => .seq (.cnot p.1 p.2) (rseqC l)

theorem rseqC_valid : ∀ (l : List (Wire n × Wire n)) β, (rseqC l).Valid β
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, rseqC_valid l _⟩

/-- Action of a CNOT list in which no control is a target and every gate is non-degenerate. -/
theorem rseqC_perm : ∀ (l : List (Wire n × Wire n)),
    (∀ p ∈ l, ∀ p' ∈ l, p.1 ≠ p'.2) → ∀ β w,
      (rseqC l).perm β w = β w + (l.map fun p ↦ if p.2 = w then β p.1 else 0).sum
  | [], _, β, w => by simp [rseqC, RProg.perm]
  | p :: l, hl, β, w => by
      have hl' : ∀ q ∈ l, ∀ q' ∈ l, q.1 ≠ q'.2 := fun q hq q' hq' ↦
        hl q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq')
      have hpp : p.1 ≠ p.2 := hl p (List.mem_cons_self) p (List.mem_cons_self)
      have hq : ∀ q ∈ l, cnotPerm p.1 p.2 β q.1 = β q.1 := by
        intro q hq
        rw [cnotPerm_apply_of_ne hpp, Function.update_of_ne]
        exact hl q (List.mem_cons_of_mem _ hq) p List.mem_cons_self
      change (rseqC l).perm (cnotPerm p.1 p.2 β) w = _
      rw [rseqC_perm l hl' (cnotPerm p.1 p.2 β) w]
      have hsum : (l.map fun q ↦ if q.2 = w then cnotPerm p.1 p.2 β q.1 else 0).sum =
          (l.map fun q ↦ if q.2 = w then β q.1 else 0).sum := by
        congr 1
        apply List.map_congr_left
        intro q hqm
        rw [hq q hqm]
      rw [hsum, List.map_cons, List.sum_cons, cnotPerm_apply_of_ne hpp]
      by_cases hw : p.2 = w
      · subst hw
        simp only [Function.update_self, if_true]
        ring
      · rw [Function.update_of_ne (Ne.symm hw), if_neg hw, zero_add]

end LP1Proof
