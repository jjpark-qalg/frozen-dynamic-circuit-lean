/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

General store-elimination transform.

`elim v P k σ` turns a dynamic circuit `P` over a classical store `Store W` into a dynamic circuit
over a single classical variable `v : V`. The classical store of `P` is carried in the Lean argument
`σ` (the branch of the program text), the continuation `k` receives the store after `P`.
* measurement `measure i r` becomes `measure v r; qIf (v = 1) (k σ[i↦1]) (k σ[i↦0])`;
* `qIf b t f` is decided at the Lean level on `σ` (only one branch is kept);
* gates are kept. The proofs below are by structural induction on `P`; no concrete program is ever
  unfolded.
-/
module

public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.Circuits.ResourceCounting
public import QuantumComputation.QuantumHoareLogic.CleanAncilla

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder QHLExpectation InnerProductSpace

set_option linter.unusedSectionVars false

namespace G2CPS

/-- Store elimination with continuation (the definition is repeated verbatim in the statement files). -/
def elim {W V : Type} [DecidableEq W] {n : ℕ} (v : V) :
    DynamicCircuit W n → (Store W → DynamicCircuit V n) → Store W → DynamicCircuit V n
  | .circuit c, k, σ => .seq (.circuit c) (k σ)
  | .measure i r, k, σ =>
      .seq (.measure v r) (.qIf (fun τ ↦ τ v = 1) (k (Function.update σ i 1)) (k (Function.update σ i 0)))
  | @DynamicCircuit.qIf _ _ b _ t f, k, σ => if b σ then elim v t k σ else elim v f k σ
  | .seq p q, k, σ => elim v p (fun σ' ↦ elim v q k σ') σ

/-- The single-variable program: start from the all-zero store, end with the identity. -/
def tree {W V : Type} [DecidableEq W] {n : ℕ} (v : V) (P : DynamicCircuit W n) : DynamicCircuit V n :=
  elim v P (fun _ ↦ .identity) (fun _ ↦ 0)

section transfer

variable {W V : Type} [DecidableEq W] [DecidableEq V] {n : ℕ}

/-- A circuit's weakest precondition at a store depends only on the postcondition at that store. -/
theorem wp_circuit_congr (c : Circuit n) (A : CQAssertion (Store V) (2 ^ n))
    (B : CQAssertion (Store W) (2 ^ n)) (τ : Store V) (σ : Store W) (h : A τ = B σ) :
    wp (c.compile (Var := V)) A τ = wp (c.compile (Var := W)) B σ := by
  induction c generalizing A B with
  | identity => simpa [Circuit.compile] using h
  | gate g r => simp [Circuit.compile, h]
  | seq c₁ c₂ ih₁ ih₂ =>
      simp only [Circuit.compile, wp_qSeq]
      exact ih₁ _ _ (ih₂ _ _ h)

/-- **Transfer (H4).** If the continuation's weakest precondition does not depend on the
single-variable store and equals `Θ` at the carried store, then `elim` has the weakest
precondition of the original program at the carried store. -/
theorem wp_elim (v : V) (P : DynamicCircuit W n) :
    ∀ (k : Store W → DynamicCircuit V n) (Φ : CQAssertion (Store V) (2 ^ n))
      (Θ : CQAssertion (Store W) (2 ^ n)),
      (∀ σ τ, wp (k σ).compile Φ τ = Θ σ) →
      ∀ σ τ, wp (elim v P k σ).compile Φ τ = wp P.compile Θ σ := by
  induction P with
  | circuit c =>
      intro k Φ Θ hk σ τ
      simp only [elim, DynamicCircuit.compile_seq, DynamicCircuit.compile_circuit, wp_qSeq]
      exact wp_circuit_congr c _ _ τ σ (hk σ τ)
  | measure i r =>
      intro k Φ Θ hk σ τ
      simp only [elim, DynamicCircuit.compile_seq, DynamicCircuit.compile_measure,
        DynamicCircuit.compile_qIf, wp_qSeq, measureRegister, wp_qMeasure]
      have key : ∀ o : Fin (2 ^ 1),
          (wp (qIf (fun τ ↦ τ v = 1) (k (Function.update σ i 1)).compile
              (k (Function.update σ i 0)).compile) Φ) (Store.subst τ v (fun _ ↦ ((o : ℕ) : ℤ))) =
            Θ (Store.subst σ i (fun _ ↦ ((o : ℕ) : ℤ))) := by
        intro o
        rw [wp_qIf]
        simp only [Store.subst_self, Store.subst_eq_update]
        rcases o with ⟨_ | _ | o, ho⟩
        · simp [hk]
        · simp [hk]
        · simp at ho
      rw [CQAssertion.qMeasure, CQAssertion.qMeasure]
      show Observable.sum _ _ = Observable.sum _ _
      congr 1
      funext o
      simp only [CQAssertion.conj_apply, CQAssertion.subst_apply]
      congr 1
      exact key o
  | qIf b t f iht ihf =>
      intro k Φ Θ hk σ τ
      simp only [elim, DynamicCircuit.compile_qIf, wp_qIf]
      by_cases hb : b σ
      · simp only [hb, ite_true]; exact iht k Φ Θ hk σ τ
      · simp only [hb, ite_false]; exact ihf k Φ Θ hk σ τ
  | seq p q ihp ihq =>
      intro k Φ Θ hk σ τ
      simp only [elim, DynamicCircuit.compile_seq, wp_qSeq]
      exact ihp _ Φ _ (fun σ' τ' ↦ ihq k Φ Θ hk σ' τ') σ τ

/-- **Count (H3).** `count` of `elim` is at most the count of the original program plus a bound
on the continuation (measurement 0, `qIf` takes the larger branch). -/
theorem count_elim {a : ℕ} (g : PrimitiveGate a) (v : V) (P : DynamicCircuit W n) :
    ∀ (k : Store W → DynamicCircuit V n) (C : ℕ), (∀ σ, (k σ).count g ≤ C) →
      ∀ σ, (elim v P k σ).count g ≤ P.count g + C := by
  induction P with
  | circuit c =>
      intro k C hk σ
      simp only [elim, DynamicCircuit.count]
      exact Nat.add_le_add_left (hk σ) _
  | measure i r =>
      intro k C hk σ
      simp only [elim, DynamicCircuit.count]
      have h1 := hk (Function.update σ i 1)
      have h0 := hk (Function.update σ i 0)
      omega
  | qIf b t f iht ihf =>
      intro k C hk σ
      simp only [elim, DynamicCircuit.count]
      by_cases hb : b σ
      · simp only [hb, ite_true]
        have := iht k C hk σ
        omega
      · simp only [hb, ite_false]
        have := ihf k C hk σ
        omega
  | seq p q ihp ihq =>
      intro k C hk σ
      simp only [elim, DynamicCircuit.count]
      have := ihp (fun σ' ↦ elim v q k σ') (q.count g + C) (fun σ' ↦ ihq k C hk σ') σ
      omega

theorem count_tree {a : ℕ} (g : PrimitiveGate a) (v : V) (P : DynamicCircuit W n) :
    (tree v P).count g ≤ P.count g := by
  have := count_elim g v P (fun _ ↦ .identity) 0 (fun _ ↦ by simp) (fun _ ↦ 0)
  simpa [tree] using this

/-- Every `qIf` has branches with the same count of `g` (checked by the kernel on a concrete
program). -/
def qIfBal {a : ℕ} (g : PrimitiveGate a) : DynamicCircuit W n → Bool
  | .circuit _ => true
  | .measure _ _ => true
  | @DynamicCircuit.qIf _ _ _ _ t f => (t.count g == f.count g) && qIfBal g t && qIfBal g f
  | .seq p q => qIfBal g p && qIfBal g q

/-- **Count equality.** When every `qIf` is balanced for `g`, `elim` keeps the count exactly. -/
theorem count_elim_eq {a : ℕ} (g : PrimitiveGate a) (v : V) (P : DynamicCircuit W n) :
    qIfBal g P = true → ∀ (k : Store W → DynamicCircuit V n) (C : ℕ), (∀ σ, (k σ).count g = C) →
      ∀ σ, (elim v P k σ).count g = P.count g + C := by
  induction P with
  | circuit c =>
      intro _ k C hk σ
      simp only [elim, DynamicCircuit.count, hk]
  | measure i r =>
      intro _ k C hk σ
      simp only [elim, DynamicCircuit.count, hk, max_self, zero_add]
  | qIf b t f iht ihf =>
      intro hb k C hk σ
      simp only [qIfBal, Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨⟨he, ht⟩, hf⟩ := hb
      simp only [elim, DynamicCircuit.count]
      by_cases hc : b σ
      · simp only [hc, ite_true, iht ht k C hk σ, he, max_self]
      · simp only [hc, ite_false, ihf hf k C hk σ, he, max_self]
  | seq p q ihp ihq =>
      intro hb k C hk σ
      simp only [qIfBal, Bool.and_eq_true] at hb
      simp only [elim, DynamicCircuit.count]
      rw [ihp hb.1 (fun σ' ↦ elim v q k σ') (q.count g + C) (fun σ' ↦ ihq hb.2 k C hk σ') σ]
      omega

theorem count_tree_eq {a : ℕ} (g : PrimitiveGate a) (v : V) (P : DynamicCircuit W n)
    (h : qIfBal g P = true) : (tree v P).count g = P.count g := by
  have := count_elim_eq g v P h (fun _ ↦ .identity) 0 (fun _ ↦ by simp) (fun _ ↦ 0)
  simpa [tree] using this

/-- A Hoare triple gives the pointwise weakest-precondition inequality against every partial
density operator (point-mass cq-state). -/
theorem triple_pointwise {d : ℕ} [NeZero d] {Θ Ψ : CQAssertion (Store W) d} {c : QProg W d}
    (h : ⦃ Θ ⦄ c ⦃ Ψ ⦄) (σ : Store W) (ρ : 𝒟 (Fin d)) :
    ⟪(Θ σ).1, ρ.1⟫_ℝ ≤ ⟪(wp c Ψ σ).1, ρ.1⟫_ℝ := by
  classical
  have hs : HasSum (fun σ' : Store W ↦ (if σ' = σ then ρ else 0 : 𝒟 (Fin d)).trace) ρ.trace := by
    have : (fun σ' : Store W ↦ (if σ' = σ then ρ else 0 : 𝒟 (Fin d)).trace) =
        fun σ' ↦ if σ' = σ then ρ.trace else 0 := by
      funext σ'
      split_ifs <;> simp [PartialDensityOperator.trace_zero]
    rw [this]
    exact hasSum_ite_eq σ ρ.trace
  let Δ : CQState (Store W) d :=
    ⟨fun σ' ↦ if σ' = σ then ρ else 0, ρ.trace, hs, PartialDensityOperator.trace_le_one ρ⟩
  have e : ∀ A : CQAssertion (Store W) d, 𝔼[Δ ⊨ A] = ⟪(A σ).1, ρ.1⟫_ℝ := by
    intro A
    rw [expect_eq_tsum, tsum_eq_single σ]
    · simp [Δ]
    · intro b hb
      simp [Δ, hb]
  have h1 := h Δ
  rw [← expect_wp, e, e] at h1
  exact h1

/-- **Closure transfer.** Any `RealizesCleanSubroutine` proved for a store program transfers to
its single-variable tree, with the same registers and the same unitary. -/
theorem realizesCleanSubroutine_tree {k m : ℕ} (v : V) (P : DynamicCircuit W n)
    (rTarget : QRegister k n) (rAnc : QRegister m n) (hdisj : rTarget.DisjointWires rAnc)
    (U : Unitary (2 ^ k))
    (h : RealizesCleanSubroutine rTarget rAnc hdisj U P.compile) :
    RealizesCleanSubroutine rTarget rAnc hdisj U (tree v P).compile := by
  intro M
  have hM := h M
  apply Triple.infer
  intro Δ
  rw [expect_eq_tsum, expect_eq_tsum]
  refine Summable.tsum_le_tsum (fun τ ↦ ?_) (summable_expect _ _) (summable_expect _ _)
  have hw := wp_elim v P (fun _ ↦ .identity)
    (CQAssertion.restrictToZeroAncilla (fun _ ↦ M) rAnc)
    (CQAssertion.restrictToZeroAncilla (fun _ ↦ M) rAnc)
    (fun _ _ ↦ rfl) (fun _ ↦ 0) τ
  rw [tree, hw]
  exact triple_pointwise hM (fun _ ↦ 0) (Δ τ)

end transfer

end G2CPS
