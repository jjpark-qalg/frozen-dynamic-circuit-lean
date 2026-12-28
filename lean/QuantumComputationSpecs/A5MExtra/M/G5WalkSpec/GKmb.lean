/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Earlier copy, in namespace `G5WalkSpec`, of the translation of `A5MSpec/M/G5P1Spec/GKmb.lean`.
Kept only because the refuted statements of `Chain.lean` and `Blocks.lean` are stated with it.
-/
import QuantumComputationSpecs.A5MSpec.M.LP1Spec.Kmb

open Operator QProg

namespace G5WalkSpec

open LP1Spec

variable {n : ℕ}

/-- The extended instruction set: every L-P1 kmx instruction (`base`), plus the two standalone
conditional phases produced by a `PUSH_CONDITION … POP_CONDITION` bracket. -/
inductive GInstr where
  | base (i : KInstr)        -- any instruction already covered by `LP1Spec.translate`
  | condZ (q v : ℕ)          -- `PUSH_CONDITION if bv ; Z q ; POP_CONDITION`
  | condCZ (a c v : ℕ)       -- `PUSH_CONDITION if bv ; CZ a c ; POP_CONDITION`
  deriving DecidableEq, Repr

namespace GInstr

/-- kmx text of one extended instruction (inverse of the bracket parser). -/
def toKmx : GInstr → String
  | .base i => i.toKmx
  | .condZ q v => s!"PUSH_CONDITION if b{v}\nZ q{q}\nPOP_CONDITION"
  | .condCZ a c v => s!"PUSH_CONDITION if b{v}\nCZ q{a} q{c}\nPOP_CONDITION"

/-- Translation of one extended instruction on its own.  `base` delegates to the fixed L-P1 rule
`LP1Spec.translate1`; the two new rules emit the library's conditional phase. -/
def translate1 : GInstr → DynamicCircuit ℕ n
  | .base i => LP1Spec.translate1 i
  | .condZ q v => match wire? (n := n) q with
      | some q' => .qIf (fun σ ↦ σ v = 1) (.circuit (Circuit.Z q')) .identity
      | none => .identity
  | .condCZ a c v =>
      match wire? (n := n) a, wire? (n := n) c with
      | some a', some c' =>
          if h : a' ≠ c' then .qIf (fun σ ↦ σ v = 1) (.circuit (czCirc a' c' h)) .identity
          else .identity
      | _, _ => .identity

end GInstr

/-- The L-P1 greedy pairing, as a head function (returns the merged `andCompute`/`andUncompute`
piece when the first two instructions form an L-P1 pattern).  New instructions never pair. -/
def pairHead? : GInstr → GInstr → Option (DynamicCircuit ℕ n)
  | .base (.r t), .base (.ccx a b t₂) => andComputeOf? (n := n) t a b t₂
  | .base (.hmr q v), .base (.czIf a c v₂) => andUncomputeOf? (n := n) q v a c v₂
  | _, _ => none

/-- Translation of the extended instruction `i` followed by `l` (simple recursion on the list; the
L-P1 greedy left-to-right pairing is isolated in `pairHead?`). -/
def translateGFrom : GInstr → List GInstr → DynamicCircuit ℕ n
  | i, [] => GInstr.translate1 i
  | i, j :: rest =>
      match pairHead? (n := n) i j with
      | some c =>
          match rest with
          | [] => c
          | k :: rest' => .seq c (translateGFrom k rest')
      | none => .seq (GInstr.translate1 i) (translateGFrom j rest)

/-- **The extended translation rule.** -/
def translateG : List GInstr → DynamicCircuit ℕ n
  | [] => .identity
  | i :: rest => translateGFrom i rest

/-! ## On lists without brackets the translation agrees with `LP1Spec.translate` -/

/-- Embed an L-P1 instruction list into the extended type. -/
abbrev embed (l : List KInstr) : List GInstr := l.map GInstr.base

/-- On embedded L-P1 instructions, `pairHead?` is exactly the L-P1 pairing. -/
theorem pairHead?_base (i j : KInstr) :
    pairHead? (n := n) (.base i) (.base j) =
      (match i, j with
        | .r t, .ccx a b t₂ => andComputeOf? (n := n) t a b t₂
        | .hmr q v, .czIf a c v₂ => andUncomputeOf? (n := n) q v a c v₂
        | _, _ => none) := by
  cases i <;> cases j <;> rfl

theorem translateGFrom_base (i : KInstr) (l : List KInstr) :
    translateGFrom (n := n) (.base i) (l.map GInstr.base) = LP1Spec.translateFrom (n := n) i l := by
  induction i, l using LP1Spec.translateFrom.induct (n := n) <;>
    simp_all only [translateGFrom, LP1Spec.translateFrom, GInstr.translate1, pairHead?_base,
      List.map_cons, List.map_nil, reduceCtorEq]

/-- **Preservation theorem.** `translateG` restricted to L-P1 instruction lists equals
`LP1Spec.translate`. -/
theorem translateG_embed (l : List KInstr) :
    translateG (n := n) (embed l) = LP1Spec.translate l := by
  cases l with
  | nil => rfl
  | cons i rest =>
      simpa [translateG, embed, LP1Spec.translate] using translateGFrom_base (n := n) i rest

end G5WalkSpec
