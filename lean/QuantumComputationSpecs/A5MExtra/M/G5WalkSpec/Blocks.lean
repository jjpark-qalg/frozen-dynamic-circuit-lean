/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Two early block-level statements.  BOTH ARE FALSE: they are refuted in
`A5MExtra/M/facts_g5walka/`.  Each `sorry` is deliberate: the file only records the statements.
Nothing outside the refutation files imports it.
-/
import QuantumComputationSpecs.A5MExtra.M.G5WalkSpec.GKmb
import QuantumComputationSpecs.A5MExtra.M.G5WalkSpec.Chain

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5WalkSpec.Blocks

open LP1Spec LP1Proof G5WalkSpec

/-- The record bit of store variable `v` (same as `LP1Spec.recBit`; defined locally because this
module lives on the `LP1Proof.Debt` side of the library). -/
def recBit (σ : Store ℕ) (v : ℕ) : ZMod 2 := if σ v = 1 then 1 else 0

/-- Number of wires = qubits of the circuit. -/
abbrev N : ℕ := 108

/-- Well-formed block: every instruction's wires are `< N` (so `translateG` never falls back to the
`skip`/`identity` branch and the greedy pairing fires exactly on the in-range patterns). -/
def BlockWF (l : List GInstr) : Prop := ∀ i ∈ l,
  (match i with
    | .base ki => ki.wellFormed N
    | .condZ q _ => q < N
    | .condCZ a c _ => a < N ∧ c < N ∧ a ≠ c)

/-! ## The refuted statements -/

/-- **A false statement** (refuted by `block_count_TOFF_false` in `facts_g5walka/TOFFProbe.lean`): every
well-formed block compiles without Toffoli gates. -/
theorem block_count_TOFF (l : List GInstr) (hwf : BlockWF l) :
    (translateG (n := N) l).count PrimitiveGate.TOFF = 0 := by
  sorry

/-- **A false statement** (refuted by `not_walk_load` in `facts_g5walka/Final.lean`): a realization lemma
for the block `walk_load`, stated for an arbitrary instruction list. -/
theorem walk_load_realizes (l : List GInstr)
    (rec : ℕ → BitAssignment N → ZMod 2) (cst : ℕ → ZMod 2) (W : ℕ → Prop) (hW0 : W 0)
    (ps : List (LP1Proof.Pc N)) (S : BitAssignment N → Prop)
    (hdecomp : translateG (n := N) l = LP1Proof.seqL ps)
    (hfresh : Chain.FreshL rec ps) (hcomp : ∀ w β, rec w (LP1Proof.runL ps β) = rec w β)
    (hW : ∀ v a, LP1Proof.Pc.hmr v a ∈ ps → W v)
    (hDv : ∀ v a, LP1Proof.Pc.hmr v a ∈ ps → DebtIgnores (fun u ↦ u = v) (noDebt : Debt ℕ N))
    (hS : ∀ β, S β → LP1Proof.okL rec cst ps β) :
    RealizesWithDebt (translateG (n := N) l) S (LP1Proof.runL ps) W noDebt
      (fun σ γ ↦ LP1Proof.ndL rec cst ps σ γ) := by
  sorry

end G5WalkSpec.Blocks
