/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

An early block-level chain rule, `chain_gen`.  THE STATEMENT IS FALSE: it is refuted in
`A5MExtra/M/facts_g5walka/Final.lean`.  Its `sorry` is deliberate: the file only records the statement.
Nothing outside the refutation files imports it.
-/
import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Chain

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5WalkSpec.Chain

open LP1Spec LP1Proof

variable {n : ℕ}

/-! ## Record freshness without the per-piece invariance clause -/

/-- `FreshL` is `LP1Proof.GoodL` with its middle conjunct (`∀ w β, rec w (p.map β) = rec w β`,
per-piece invariance) removed: record variables are nonzero and never reused, and `rec` does not
read a measured wire.  This is the part of `GoodL` that stays true under negated-control conjugation. -/
def FreshL (rec : ℕ → BitAssignment n → ZMod 2) : List (Pc n) → Prop
  | [] => True
  | p :: ps =>
      (∀ v a, p = .hmr v a → v ≠ 0 ∧ (∀ a', Pc.hmr v a' ∉ ps) ∧
        (∀ w β x, rec w (Function.update β a x) = rec w β)) ∧ FreshL rec ps

/-- `GoodL` keeps all of `FreshL`. -/
theorem goodL_imp_freshL (rec : ℕ → BitAssignment n → ZMod 2) :
    ∀ ps : List (Pc n), GoodL rec ps → FreshL rec ps
  | [], _ => trivial
  | p :: ps, hG => ⟨hG.1, goodL_imp_freshL rec ps hG.2.2⟩

/-- `GoodL`'s per-piece invariance implies invariance under the whole composite run `runL ps`. This
is exactly the hypothesis `chain_gen` asks for, so `chain_gen`'s hypotheses are implied by `GoodL`. -/
theorem goodL_composite (rec : ℕ → BitAssignment n → ZMod 2) :
    ∀ (ps : List (Pc n)), GoodL rec ps → ∀ w β, rec w (runL ps β) = rec w β
  | [], _, _, _ => rfl
  | p :: ps, hG, w, β => by
      show rec w (runL ps (p.map β)) = rec w β
      rw [goodL_composite rec ps hG.2.2 w (p.map β)]
      exact hG.2.1 w β

/-! ## Extensional debts (the associativity / commutation-order obstruction) -/

/-- Two debts equal as functions on the valid outputs give the same realization.  This is why the
reassociation of the AND cube factors (generation order vs repayment order) does not matter in this
judgment: the debt is compared extensionally.  (A packaging of `realizesWithDebt_congr_out`.) -/
theorem realizesWithDebt_debt_ext {P : DynamicCircuit ℕ n} {S : BitAssignment n → Prop}
    {g : BitAssignment n → BitAssignment n} {wr : ℕ → Prop} {φin φout φout' : Debt ℕ n}
    (h : RealizesWithDebt P S g wr φin φout) (he : ∀ σ γ, φout σ γ = φout' σ γ) :
    RealizesWithDebt P S g wr φin φout' :=
  realizesWithDebt_congr_out h (fun σ γ _ ↦ he σ γ)

/-! ## The refuted statement -/

/-- **A false statement**, kept in the form in which we first wrote it.  It is the chain theorem
`LP1Proof.chain` with the invariance of `rec` asked only of the whole segment (`hcomp`) instead of each
piece.  Its negation is proved in `A5MExtra/M/facts_g5walka/Final.lean` (`not_chain_gen`). -/
theorem chain_gen (rec : ℕ → BitAssignment n → ZMod 2) (cst : ℕ → ZMod 2) (W : ℕ → Prop)
    (hW0 : W 0) (ps : List (Pc n)) (S : BitAssignment n → Prop) (D : Debt ℕ n)
    (hfresh : FreshL rec ps) (hcomp : ∀ w β, rec w (runL ps β) = rec w β)
    (hW : ∀ v a, Pc.hmr v a ∈ ps → W v)
    (hD0 : DebtIgnores (fun u ↦ u = 0) D)
    (hDv : ∀ v a, Pc.hmr v a ∈ ps → DebtIgnores (fun u ↦ u = v) D)
    (hDinv : ∀ p ∈ ps, ∀ σ β, D σ (p.map β) = D σ β)
    (hS : ∀ β, S β → okL rec cst ps β) :
    RealizesWithDebt (seqL ps) S (runL ps) W D (fun σ γ ↦ D σ γ + ndL rec cst ps σ γ) ∧
      (∀ β β', S β → S β' → runL ps β = runL ps β' → β = β') := by
  sorry

end G5WalkSpec.Chain
