/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The **whole circuit body** as one literal instruction list. Definitions only.

`body` is the kmx text of the circuit, lines [52, 53708) (0-based, half-open; lines 0–51 are the
register declarations), 53,656 kmx lines = 38,376 extended instructions, as the concatenation of
literal data segments in circuit order:

| part            | kmx lines        | lines  | source                                                   |
|-----------------|------------------|--------|----------------------------------------------------------|
| `bAddY`         | [52, 289)        | 237    | `G5P2Spec/Data/BAddY.lean`                          |
| `frontendUFwd`  | [289, 433)       | 144    | `Data/FrontendUFwd.lean`                            |
| `gap0`          | [433, 437)       | 4      | `Data/Gap0.lean`                                    |
| `walkLoad`      | [437, 10774)     | 10,337 | `Data/WalkLoad0..3.lean` (4 parts)                  |
| `sliceC`        | [10774, 53516)   | 42,742 | `G5P1Spec.sliceC` (12 `G5P1Spec.Data.*` segments) |
| `frontendURev`  | [53516, 53708)   | 192    | `Data/FrontendURev.lean`                            |

The definitions of `G5P1Spec` are used unchanged, so `chain_meas_core` applies to `body` as it is.

`A5MExtra/M/G5P2Spec/Check.lean` holds the static facts (`#guard`); `EmitKmx.lean` beside it emits the kmx text of every
part and of `body` for the SHA-256 round trip.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Slices
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Sim
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.BAddY
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.FrontendUFwd
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.Gap0
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.WalkLoad0
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.WalkLoad1
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.WalkLoad2
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.WalkLoad3
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Data.FrontendURev

@[expose] public section

namespace G5P2Spec

open G5P1Spec G5P2Spec.Data

/-- walk_load, kmx [437, 10774) (80 deferred records `b1`–`b80` are generated here). -/
def walkLoad : List GInstr := walkLoad0 ++ walkLoad1 ++ walkLoad2 ++ walkLoad3

/-- Everything before `G5P1Spec.sliceC`: b_add_Y · frontend_U_fwd · gap · walk_load,
kmx [52, 10774). -/
def pre : List GInstr := bAddY ++ frontendUFwd ++ gap0 ++ walkLoad

/-- Everything after `G5P1Spec.sliceC`: frontend_U_rev, kmx [53516, 53708). -/
def post : List GInstr := frontendURev

/-- **The whole circuit body**, kmx [52, 53708). -/
def body : List GInstr := pre ++ sliceC ++ post

/-- The 20 literal data segments of `body` in circuit order (8 new, 12 frozen), with their names.
`Check.lean`: `body = (bodySegs.map (·.2)).flatten`, and no L-P1 pair straddles a boundary. -/
def bodySegs : List (String × List GInstr) :=
  [("b_add_Y", bAddY), ("frontend_U_fwd", frontendUFwd), ("gap0", gap0),
   ("walk_load0", walkLoad0), ("walk_load1", walkLoad1), ("walk_load2", walkLoad2),
   ("walk_load3", walkLoad3),
   ("b_add_C0", G5P1Spec.Data.bAddC0), ("barrel_fwd", G5P1Spec.Data.barrelFwd),
   ("gap1", G5P1Spec.Data.gap1), ("horner_inner_fwd", G5P1Spec.Data.hornerInnerFwd),
   ("horner_outer_fwd", G5P1Spec.Data.hornerOuterFwd),
   ("guard_restore", G5P1Spec.Data.guardRestore), ("b_unconj", G5P1Spec.Data.bUnconj),
   ("horner_inner_rev", G5P1Spec.Data.hornerInnerRev), ("barrel_rev", G5P1Spec.Data.barrelRev),
   ("gap2", G5P1Spec.Data.gap2), ("unlookup", G5P1Spec.Data.unlookup),
   ("joint_walk", G5P1Spec.Data.jointWalk), ("frontend_U_rev", frontendURev)]

/-- No L-P1 pair (`R t ; CCX a b t` ↦ `andCompute`, `HMR q v ; CZ a c if v` ↦ `andUncompute`)
is formed by the last instruction of `a` and the first of `b`. -/
def noPairAcross (a b : List GInstr) : Bool :=
  match a.getLast?, b.head? with
  | some x, some y => (pairHead? (n := N) x y).isNone
  | _, _ => true

/-- `noPairAcross` for every pair of consecutive lists. -/
def noPairChain : List (List GInstr) → Bool
  | a :: b :: rest => noPairAcross a b && noPairChain (b :: rest)
  | _ => true

/-- Store variables written (by an `HMR`) exactly once in the list. -/
def onceVars (l : List GInstr) : List ℕ :=
  let hv := hmrVars l
  hv.dedup.filter fun v ↦ hv.count v = 1

/-! ## The record ledger (computable; the static source of the closure table) -/

/-- One `HMR` event of a list: position (index in the list), kmx line offset from the start of the
list, variable, measured wire, the number of reads by the adjacent L-P1 partner `CZ … if`
(`adj`, 0 or 1), and the number of all other conditional phases on the variable (`later`) up to
the next write of the variable or the end of the list. -/
structure Rec where
  pos : ℕ
  line : ℕ
  var : ℕ
  wire : ℕ
  adj : ℕ
  later : ℕ
  deriving Repr, DecidableEq

/-- Fold state of the ledger: open event per variable, closed events, position, kmx line offset,
the variable of the `HMR` that is the previous instruction (if any), and the number of conditional
reads of a variable that has no open event (read before written). -/
structure LedgerSt where
  opn : Array (Option Rec)
  closed : Array Rec := #[]
  pos : ℕ := 0
  line : ℕ := 0
  prev : Option ℕ := none
  orphan : ℕ := 0

/-- A conditional read of `v`; `adjOK`: the instruction is an inline `CZ … if`. -/
def LedgerSt.read (s : LedgerSt) (v : ℕ) (adjOK : Bool) : LedgerSt :=
  match s.opn.getD v none with
  | none => { s with orphan := s.orphan + 1 }
  | some r =>
      if adjOK && s.prev == some v then { s with opn := s.opn.set! v (some { r with adj := r.adj + 1 }) }
      else { s with opn := s.opn.set! v (some { r with later := r.later + 1 }) }

/-- One instruction of the ledger fold. -/
def LedgerSt.step (s : LedgerSt) (i : GInstr) : LedgerSt :=
  let s' : LedgerSt :=
    match i with
    | .base (.hmr q v) =>
        let closed := match s.opn.getD v none with
          | some r => s.closed.push r
          | none => s.closed
        { s with opn := s.opn.set! v (some ⟨s.pos, s.line, v, q, 0, 0⟩), closed := closed }
    | .base (.czIf _ _ v) => s.read v true
    | .condZ _ v => s.read v false
    | .condCZ _ _ v => s.read v false
    | _ => s
  { s' with
    pos := s.pos + 1, line := s.line + i.kmxLines,
    prev := match i with
      | .base (.hmr _ v) => some v
      | _ => none }

/-- Final ledger state of a list. -/
def ledgerSt (l : List GInstr) : LedgerSt :=
  l.foldl LedgerSt.step { opn := Array.replicate (varBound l) none }

/-- **All `HMR` events of a list**, in circuit order. -/
def ledger (l : List GInstr) : List Rec :=
  let s := ledgerSt l
  ((s.closed.toList ++ s.opn.toList.filterMap id).mergeSort fun a b ↦ a.pos ≤ b.pos)

/-- Conditional reads of a variable before any write of it (0 for a closed list). -/
def orphanReads (l : List GInstr) : ℕ := (ledgerSt l).orphan

/-- **Deferred records**: `HMR` events with a read other than the adjacent pair partner. -/
def deferred (l : List GInstr) : List Rec := (ledger l).filter fun r ↦ r.later > 0

/-- kmx line intervals `[a, b)` of the segments of `bodySegs` (first line = 52). -/
def segBounds : List (String × ℕ × ℕ) :=
  (bodySegs.foldl (fun (acc : List (String × ℕ × ℕ) × ℕ) p ↦
    (acc.1 ++ [(p.1, acc.2, acc.2 + kmxLineCount p.2)], acc.2 + kmxLineCount p.2)) ([], 52)).1

/-- Number of deferred records of `body` generated in each segment (by kmx line of the `HMR`). -/
def deferredPerSeg : List (String × ℕ) :=
  let d := deferred body
  segBounds.map fun (nm, a, b) ↦ (nm, (d.filter fun r ↦ a ≤ r.line + 52 ∧ r.line + 52 < b).length)

end G5P2Spec
