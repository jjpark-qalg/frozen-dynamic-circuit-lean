/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The translation `translateG` from the instruction list of the circuit file (kmx text) to the library's
`DynamicCircuit`.

* Every instruction of `LP1Spec.KInstr` is translated by `LP1Spec.translate1`, and the two adjacent
  pairs `R t ; CCX a b t` and `HMR q v ; CZ a c if v` become `andCompute` and `andUncompute`
  (`LP1Spec/Kmb.lean`).
* A `PUSH_CONDITION … POP_CONDITION` bracket around one `Z` or `CZ` becomes the same phase under a
  conditional:
      PUSH_CONDITION if bv ; Z q ; POP_CONDITION       ↦  qIf (σ v = 1) (Z q) skip
      PUSH_CONDITION if bv ; CZ a c ; POP_CONDITION    ↦  qIf (σ v = 1) (CZ a c) skip
  The circuit has 7608 such brackets in `joint_walk` and 32 in `guard_restore`, each with exactly one
  instruction inside and no nesting.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Spec.Kmb

@[expose] public section

open Operator QProg

namespace G5P1Spec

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

/-- Number of kmx lines of one extended instruction. -/
def kmxLines : GInstr → ℕ
  | .base _ => 1
  | _ => 3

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

/-- Every qubit index is a wire and every gate has distinct wires (no `skip` fallback fires). -/
def wellFormed (n : ℕ) : GInstr → Bool
  | .base i => i.wellFormed n
  | .condZ q _ => q < n
  | .condCZ a c _ => a < n && c < n && a != c

end GInstr

/-- kmx text of an extended instruction list, one kmx line per line, each ended by `\n`. -/
def kmxTextG (l : List GInstr) : String :=
  String.join (l.map fun i ↦ i.toKmx ++ "\n")

/-- The L-P1 greedy pairing, as a head function.  New instructions never pair. -/
def pairHead? : GInstr → GInstr → Option (DynamicCircuit ℕ n)
  | .base (.r t), .base (.ccx a b t₂) => andComputeOf? (n := n) t a b t₂
  | .base (.hmr q v), .base (.czIf a c v₂) => andUncomputeOf? (n := n) q v a c v₂
  | _, _ => none

/-- Translation of the extended instruction `i` followed by `l`. -/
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

/-! ## Preservation: on L-P1 instruction lists the extension agrees with `LP1Spec.translate`. -/

/-- Embed an L-P1 instruction list into the extended type. -/
abbrev embed (l : List KInstr) : List GInstr := l.map GInstr.base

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

/-- **Preservation theorem** (conservative extension): `translateG` restricted to L-P1 instruction
lists equals `LP1Spec.translate`. -/
theorem translateG_embed (l : List KInstr) :
    translateG (n := n) (embed l) = LP1Spec.translate l := by
  cases l with
  | nil => rfl
  | cons i rest =>
      simpa [translateG, embed, LP1Spec.translate] using translateGFrom_base (n := n) i rest

/-! ## Syntactic statistics (computable; used by the round-trip and cost `#guard`s) -/

/-- Counts: `andC` clean-AND pairs, `andU` measured erasures, `hmrD` deferred HMRs, `condZ`,
`condCZ`, lone `CCX` (would be a `TOFF`), lone `R`, lone `CZ … if`, and all others. -/
structure GStats where
  andC : ℕ := 0
  andU : ℕ := 0
  hmrD : ℕ := 0
  condZ : ℕ := 0
  condCZ : ℕ := 0
  loneCCX : ℕ := 0
  loneR : ℕ := 0
  loneCZif : ℕ := 0
  other : ℕ := 0
  deriving Repr, DecidableEq

/-- Same left-to-right pairing as `translateG`, counting which rule fired. -/
def gstats : List GInstr → GStats
  | [] => {}
  | .base (.r t) :: tl@(.base (.ccx a b t₂) :: rest) =>
      match andComputeOf? (n := n) t a b t₂ with
      | some _ => let s := gstats rest; { s with andC := s.andC + 1 }
      | none => let s := gstats tl; { s with loneR := s.loneR + 1 }
  | .base (.hmr q v) :: tl@(.base (.czIf a c v₂) :: rest) =>
      match andUncomputeOf? (n := n) q v a c v₂ with
      | some _ => let s := gstats rest; { s with andU := s.andU + 1 }
      | none => let s := gstats tl; { s with hmrD := s.hmrD + 1 }
  | .base (.hmr _ _) :: rest => let s := gstats rest; { s with hmrD := s.hmrD + 1 }
  | .base (.r _) :: rest => let s := gstats rest; { s with loneR := s.loneR + 1 }
  | .base (.ccx _ _ _) :: rest => let s := gstats rest; { s with loneCCX := s.loneCCX + 1 }
  | .base (.czIf _ _ _) :: rest => let s := gstats rest; { s with loneCZif := s.loneCZif + 1 }
  | .condZ _ _ :: rest => let s := gstats rest; { s with condZ := s.condZ + 1 }
  | .condCZ _ _ _ :: rest => let s := gstats rest; { s with condCZ := s.condCZ + 1 }
  | _ :: rest => let s := gstats rest; { s with other := s.other + 1 }

/-- Whole-list well-formedness. -/
def wfG (n : ℕ) (l : List GInstr) : Bool := l.all (GInstr.wellFormed n)

/-- Total number of kmx lines of a list. -/
def kmxLineCount (l : List GInstr) : ℕ := (l.map GInstr.kmxLines).sum

end G5P1Spec
