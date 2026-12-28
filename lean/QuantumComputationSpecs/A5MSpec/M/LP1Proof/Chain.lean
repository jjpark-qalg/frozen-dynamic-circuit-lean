/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Generic chain theorem (groundwork for B1; not used by the proved main theorems). A list of
translated pieces (basis-permuting circuit, temporary-AND compute, measured AND erase with outcome
in store variable `0`, deferred HMR into a fresh record variable, idle) realizes, on any set of
valid inputs on which a pointwise classical run check holds, the composed classical map, with the
sum of the deferred-measurement debts as outgoing debt. The record debt of `hmr v a` is `[σ v = 1] ·
(rec v γ + cst v)` where `rec v` is a function of the state that no piece changes.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Pieces

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof

open LP1Spec

variable {n : ℕ}

/-- Translated pieces. -/
inductive Pc (n : ℕ) : Type where
  | perm (c : Circuit n) (p : Equiv.Perm (BitAssignment n)) (hc : c.eval = gU p)
  | andC (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
  | andU (c₁ c₂ a : Wire n) (h₁₂ : c₁ ≠ c₂) (h₁a : c₁ ≠ a) (h₂a : c₂ ≠ a)
  | hmr (v : ℕ) (a : Wire n)
  | idle

namespace Pc

/-- The dynamic circuit of a piece. -/
def dyn : Pc n → DynamicCircuit ℕ n
  | perm c _ _ => .circuit c
  | andC c₁ c₂ a _ h₁a h₂a => DynamicCircuit.andCompute c₁ c₂ a h₁a h₂a
  | andU c₁ c₂ a h₁₂ _ _ => DynamicCircuit.andUncompute 0 c₁ c₂ a h₁₂
  | hmr v a => hmrDeferred v a
  | idle => .identity

/-- Classical action. -/
def map : Pc n → BitAssignment n → BitAssignment n
  | perm _ p _ => p
  | andC c₁ c₂ a _ _ _ => toffPerm c₁ c₂ a
  | andU c₁ c₂ a _ _ _ => toffPerm c₁ c₂ a
  | hmr _ a => fun β ↦ Function.update β a 0
  | idle => id

/-- Pointwise side condition before the piece. -/
def ok (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) : Pc n → BitAssignment n → Prop
  | andC _ _ a _ _ _, β => β a = 0
  | andU c₁ c₂ a _ _ _, β => β a = β c₁ * β c₂
  | hmr v a, β => β a = rec v β + cst v
  | _, _ => True

/-- Debt created by the piece. -/
def debt (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) : Pc n → Debt ℕ n
  | hmr v _ => hmrDebt v (fun β ↦ rec v β + cst v)
  | _ => fun _ _ ↦ 0

end Pc

/-- Sequence of pieces (with a trailing `identity`). -/
def seqL : List (Pc n) → DynamicCircuit ℕ n
  | [] => .identity
  | p :: ps => .seq p.dyn (seqL ps)

/-- Classical run. -/
def runL : List (Pc n) → BitAssignment n → BitAssignment n
  | [] => id
  | p :: ps => runL ps ∘ p.map

/-- Pointwise run check. -/
def okL (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) :
    List (Pc n) → BitAssignment n → Prop
  | [], _ => True
  | p :: ps, β => p.ok rec cst β ∧ okL rec cst ps (p.map β)

/-- Accumulated record debt. -/
def ndL (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) : List (Pc n) → Debt ℕ n
  | [] => fun _ _ ↦ 0
  | p :: ps => fun σ γ ↦ p.debt rec cst σ γ + ndL rec cst ps σ γ

/-- Syntactic side conditions: record variables are nonzero and fresh, `rec` is unchanged by every
piece and does not depend on measured wires. -/
def GoodL (rec : ℕ → BitAssignment n → ZMod 2) : List (Pc n) → Prop
  | [] => True
  | p :: ps =>
      (∀ v a, p = .hmr v a → v ≠ 0 ∧ (∀ a', Pc.hmr v a' ∉ ps) ∧
        (∀ w β x, rec w (Function.update β a x) = rec w β)) ∧
      (∀ w β, rec w (p.map β) = rec w β) ∧ GoodL rec ps

theorem hmrDebt_ignores {v w : ℕ} (hvw : v ≠ w) (f : BitAssignment n → ZMod 2) :
    DebtIgnores (fun u ↦ u = w) (hmrDebt v f) := by
  intro σ u val β hu
  subst hu
  simp only [hmrDebt, Function.update_of_ne hvw]

theorem debtIgnores_add {W : ℕ → Prop} {φ ψ : Debt ℕ n} (h₁ : DebtIgnores W φ)
    (h₂ : DebtIgnores W ψ) : DebtIgnores W (fun σ γ ↦ φ σ γ + ψ σ γ) := by
  intro σ u val β hu
  simp only [h₁ σ u val β hu, h₂ σ u val β hu]

theorem goodL_inv (rec : ℕ → BitAssignment n → ZMod 2) :
    ∀ (ps : List (Pc n)), GoodL rec ps → ∀ q ∈ ps, ∀ w β, rec w (q.map β) = rec w β
  | [], _, q, hq, _, _ => absurd hq List.not_mem_nil
  | p :: ps, hG, q, hq, w, β => by
    rcases List.mem_cons.mp hq with h | h
    · subst h; exact hG.2.1 w β
    · exact goodL_inv rec ps hG.2.2 q h w β

/-- Judgment of one piece with a passing debt `D`, valid inputs `S` satisfying the check. -/
theorem piece_realizes (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) (W : ℕ → Prop)
    (hW0 : W 0) (p : Pc n) (S : BitAssignment n → Prop) (D : Debt ℕ n)
    (hhmr : ∀ v a, p = .hmr v a → W v ∧ DebtIgnores (fun u ↦ u = v) D ∧
      (∀ w β x, rec w (Function.update β a x) = rec w β))
    (hD0 : DebtIgnores (fun u ↦ u = 0) D) (hDinv : ∀ σ β, D σ (p.map β) = D σ β)
    (hS : ∀ β, S β → p.ok rec cst β) :
    RealizesWithDebt p.dyn S p.map W D (fun σ γ ↦ p.debt rec cst σ γ + D σ γ) ∧
      (∀ β β', S β → S β' → p.map β = p.map β' → β = β') := by
  cases p with
  | perm c q hc =>
    refine ⟨?_, fun β β' _ _ h ↦ q.injective h⟩
    have h := circuit_debt 0 c S q hc D hD0
    refine realizesWithDebt_mono_wr (realizesWithDebt_congr_out
      (realizesWithDebt_congr_in h fun σ β _ ↦ hDinv σ β) fun σ γ _ ↦ ?_) ?_
    · simp [Pc.debt]
    · intro v hv; subst hv; exact hW0
  | andC c₁ c₂ a h₁₂ h₁a h₂a =>
    refine ⟨?_, fun β β' _ _ h ↦ (toffPerm c₁ c₂ a).injective h⟩
    have h := andC_debt 0 c₁ c₂ a h₁₂ h₁a h₂a S hS D hD0
    refine realizesWithDebt_mono_wr (realizesWithDebt_congr_out
      (realizesWithDebt_congr_in h fun σ β _ ↦ hDinv σ β) fun σ γ _ ↦ ?_) ?_
    · simp [Pc.debt]
    · intro v hv; subst hv; exact hW0
  | andU c₁ c₂ a h₁₂ h₁a h₂a =>
    refine ⟨?_, fun β β' _ _ h ↦ (toffPerm c₁ c₂ a).injective h⟩
    have h := andU_debt 0 c₁ c₂ a h₁₂ h₁a h₂a S hS D hD0
    refine realizesWithDebt_mono_wr (realizesWithDebt_congr_out
      (realizesWithDebt_congr_in h fun σ β _ ↦ hDinv σ β) fun σ γ _ ↦ ?_) ?_
    · simp [Pc.debt]
    · intro v hv; subst hv; exact hW0
  | hmr v a =>
    obtain ⟨hWv, hDv, hrec⟩ := hhmr v a rfl
    have hf : ∀ β x, (fun β ↦ rec v β + cst v) (Function.update β a x) = rec v β + cst v :=
      fun β x ↦ by simp only [hrec]
    have hinj : ∀ β β', β a = rec v β + cst v → β' a = rec v β' + cst v →
        Function.update β a 0 = Function.update β' a 0 → β = β' := by
      intro β β' hβ hβ' he
      have hr : rec v β = rec v β' := by
        rw [← hrec v β 0, ← hrec v β' 0, he]
      funext w
      by_cases hw : w = a
      · subst hw; rw [hβ, hβ', hr]
      · have := congrFun he w
        simpa [Function.update_of_ne hw] using this
    refine ⟨?_, fun β β' hβ hβ' he ↦ hinj β β' (hS β hβ) (hS β' hβ') he⟩
    have h := hmr_debt v a (fun β ↦ rec v β + cst v) hf D hDv
    have h' := realizesWithDebt_restrict h (S' := S) (fun β hβ ↦ hS β hβ)
      (fun β β' hβ hβ' he ↦ hinj β β' hβ hβ' he)
    refine realizesWithDebt_mono_wr (realizesWithDebt_congr_in h' fun σ β _ ↦ hDinv σ β) ?_
    intro u hu; subst hu; exact hWv
  | idle =>
    refine ⟨?_, fun β β' _ _ h ↦ h⟩
    have h0 := realizesCleanOn_of_soundF' (v := (0 : ℕ)) (S := S)
      (sound_identity (0 : ℕ) S (Equiv.refl (BitAssignment n)) (fun _ ↦ rfl))
    rw [Equiv.coe_refl] at h0
    have h := realizesWithDebt_frame h0 hD0
    refine realizesWithDebt_mono_wr (realizesWithDebt_congr_out
      (realizesWithDebt_congr_in h fun σ β _ ↦ ?_) fun σ γ _ ↦ ?_) ?_
    · simp [noDebt, Pc.map]
    · simp [noDebt, Pc.debt]
    · intro v hv; subst hv; exact hW0

/-- **Chain theorem.** -/
theorem chain (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) (W : ℕ → Prop)
    (hW0 : W 0) :
    ∀ (ps : List (Pc n)) (S : BitAssignment n → Prop) (D : Debt ℕ n),
      GoodL rec ps → (∀ v a, Pc.hmr v a ∈ ps → W v) →
      DebtIgnores (fun u ↦ u = 0) D →
      (∀ v a, Pc.hmr v a ∈ ps → DebtIgnores (fun u ↦ u = v) D) →
      (∀ p ∈ ps, ∀ σ β, D σ (p.map β) = D σ β) →
      (∀ β, S β → okL rec cst ps β) →
      RealizesWithDebt (seqL ps) S (runL ps) W D (fun σ γ ↦ D σ γ + ndL rec cst ps σ γ) ∧
        (∀ β β', S β → S β' → runL ps β = runL ps β' → β = β')
  | [], S, D, _, _, hD0, _, _, _ => by
    have h := (piece_realizes rec cst W hW0 .idle S D (fun _ _ h ↦ by cases h) hD0
      (fun _ _ ↦ rfl) (fun _ _ ↦ trivial))
    refine ⟨realizesWithDebt_congr_out h.1 fun σ γ _ ↦ ?_, h.2⟩
    simp [Pc.debt, ndL]
  | p :: ps, S, D, hG, hW, hD0, hDv, hDinv, hS => by
    obtain ⟨hGp, hGinv, hGps⟩ := hG
    -- the debt after `p`
    let D' : Debt ℕ n := fun σ γ ↦ D σ γ + p.debt rec cst σ γ
    have hdebt_inv : ∀ q ∈ ps, ∀ σ β, p.debt rec cst σ (q.map β) = p.debt rec cst σ β := by
      intro q hq σ β
      cases p with
      | hmr v a =>
        simp only [Pc.debt, hmrDebt, goodL_inv rec ps hGps q hq]
      | _ => rfl
    have hS' : ∀ γ, (fun γ ↦ ∃ β, S β ∧ p.map β = γ) γ → okL rec cst ps γ := by
      rintro γ ⟨β, hβ, rfl⟩; exact (hS β hβ).2
    have hD'0 : DebtIgnores (fun u ↦ u = 0) D' := by
      refine debtIgnores_add hD0 ?_
      cases p with
      | hmr v a => exact hmrDebt_ignores (hGp v a rfl).1 _
      | _ => intro σ u val β _; rfl
    have hD'v : ∀ v a, Pc.hmr v a ∈ ps → DebtIgnores (fun u ↦ u = v) D' := by
      intro v a hmem
      refine debtIgnores_add (hDv v a (List.mem_cons_of_mem _ hmem)) ?_
      cases p with
      | hmr v' a' =>
        refine hmrDebt_ignores ?_ _
        intro hvv
        subst hvv
        exact (hGp v' a' rfl).2.1 a hmem
      | _ => intro σ u val β _; rfl
    have hD'inv : ∀ q ∈ ps, ∀ σ β, D' σ (q.map β) = D' σ β := by
      intro q hq σ β
      simp only [D', hDinv q (List.mem_cons_of_mem _ hq), hdebt_inv q hq]
    have ih := chain rec cst W hW0 ps (fun γ ↦ ∃ β, S β ∧ p.map β = γ) D' hGps
      (fun v a h ↦ hW v a (List.mem_cons_of_mem _ h)) hD'0 hD'v hD'inv hS'
    have hp := piece_realizes rec cst W hW0 p S D
      (fun v a h ↦ ⟨hW v a (h ▸ List.mem_cons_self), hDv v a (h ▸ List.mem_cons_self),
        (hGp v a h).2.2⟩) hD0 (hDinv p List.mem_cons_self) (fun β hβ ↦ (hS β hβ).1)
    have hp' : RealizesWithDebt p.dyn S p.map W D D' :=
      realizesWithDebt_congr_out hp.1 fun σ γ _ ↦ by simp only [D']; ring
    have hc := realizesWithDebt_seq hp' ih.1 (fun β hβ ↦ ⟨β, hβ, rfl⟩) ih.2
    refine ⟨?_, ?_⟩
    · have hc' := realizesWithDebt_mono_wr hc (W' := W) (fun v hv ↦ by rcases hv with h | h <;> exact h)
      refine realizesWithDebt_congr_out hc' fun σ γ _ ↦ ?_
      simp only [D', ndL]
      ring
    · intro β β' hβ hβ' he
      exact hp.2 β β' hβ hβ' (ih.2 _ _ ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩ he)

end LP1Proof
