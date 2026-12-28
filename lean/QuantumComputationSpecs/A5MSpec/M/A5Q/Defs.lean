/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Definitions of the three open entries of the benchmark's problem file, in namespace `A5Q`.  They are
used by `A5MProof/Main.lean`, which fills the official entries with them.

* `arcsinAncillas p` is `58` if `p.k = 25 ∧ 1.25e-7 ≤ p.eps`, and `2 * p.k - 1` otherwise.
* `arcsinProgram p` branches on the same condition: the certified circuit `A4Spec.program`, or the
  general table circuit `generalProgram p` (lookup `t ^= z(y)`, adder `b += t`, lookup again), whose
  cost is not optimised.
* `arcsinK25ConstCost` is `491616`.

The registers of the first branch are re-indexed by `castReg` along `2 * p.k = 50` and
`arcsinAncillas p = 58`.  The benchmark's auxiliary definitions that depend on the open entries
(`arcsinTCount`, `arcsinSpacetime`, `SatisfiesArcsinSpacetimeBound`) are repeated below with the same
bodies; the first two are `noncomputable` because `arcsinProgram` is.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A4Spec.Defs
public import QuantumComputationSpecs.A5MSpec.M.A5Q.Lookup
public import QuantumComputationSpecs.A5MSpec.M.G1Disp.SolutionRound

@[expose] public section

open Operator QProg
open QuantumComputation.Specs

set_option linter.style.longLine false

namespace A5Q

open QuantumComputation.Specs.Arcsin (Var)

/-- Re-index a register along an equality of widths (used only in the `k = 25` branch). -/
def castReg {m m' n : ℕ} (h : m = m') (r : QRegister m n) : QRegister m' n := h ▸ r

/-! ## The general branch (all `k`; cost not optimised) -/

/-- Number of clean ancillas of the general table circuit: `k` table wires + `k - 1` AND-chain /
carry wires. -/
abbrev generalAncillas (p : ArcsinPrec) : ℕ := 2 * p.k - 1

/-- **General table circuit** at precision `p`: lookup of the rounding table
`G1Disp.roundTable p.k`, Gidney adder `b += t`, lookup again (our copy `A5Q.Lk.tableProgram`). -/
noncomputable def generalProgram {n : ℕ} (p : ArcsinPrec)
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (generalAncillas p) n) : DynamicCircuit Var n :=
  Lk.tableProgram Arcsin.Var.v p.k (G1Disp.roundTable p.k) rData rAnc

/-! ## Our definitions for the three official holes -/

/-- Number of clean ancilla qubits `arcsinProgram` uses at precision `p`
(`58` in the `k = 25` branch, `2 * p.k - 1` otherwise). -/
noncomputable def arcsinAncillas (p : ArcsinPrec) : ℕ :=
  if p.k = 25 ∧ 1.25e-7 ≤ p.eps then 58 else generalAncillas p

/-- Parameterized `arcsin` circuit on `2 * p.k` data wires `rData` (`p.k` output wires `b`
followed by `p.k` input wires `y`, matching `finProdFinEquiv`) and `arcsinAncillas p` clean
ancilla wires `rAnc`.  Branch `p.k = 25 ∧ 1.25e-7 ≤ p.eps`: the circuit program `A4Spec.program`;
otherwise the general table circuit `generalProgram p`. -/
noncomputable def arcsinProgram {n : ℕ} (p : ArcsinPrec)
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (arcsinAncillas p) n) : DynamicCircuit Var n :=
  if h : p.k = 25 ∧ 1.25e-7 ≤ p.eps then
    A4Spec.program (castReg (by rw [h.1]) rData)
      (castReg (by unfold arcsinAncillas; exact if_pos h) rAnc)
  else
    generalProgram p rData (castReg (by unfold arcsinAncillas; exact if_neg h) rAnc)

/-- Claimed spacetime cost bound for `arcsinProgram .k25`. -/
def arcsinK25ConstCost : ℕ := 491616

/-! ## Official auxiliary definitions over our holes (same bodies) -/

/-- `T`-gate count of `arcsinProgram p`, which the cost theorem requires to use no `TOFF` gates. -/
noncomputable abbrev arcsinTCount {n : ℕ} (p : ArcsinPrec)
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (arcsinAncillas p) n) : ℕ :=
  (arcsinProgram p rData rAnc).count PrimitiveGate.T

/-- Spacetime cost `T count * qubits` of `arcsinProgram p`, counting all
`2 * p.k + arcsinAncillas p` data and clean ancilla qubits. -/
noncomputable abbrev arcsinSpacetime {n : ℕ} (p : ArcsinPrec)
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (arcsinAncillas p) n) : ℕ :=
  arcsinTCount p rData rAnc * (2 * p.k + arcsinAncillas p)

/-- `arcsinProgram p` uses no primitive `TOFF` gates and has spacetime cost at most `cost` across
all register placements. -/
def SatisfiesArcsinSpacetimeBound (p : ArcsinPrec) (cost : ℕ) : Prop :=
  ∀ {n : ℕ}
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (arcsinAncillas p) n),
    (arcsinProgram p rData rAnc).count PrimitiveGate.TOFF = 0 ∧
      arcsinSpacetime p rData rAnc ≤ cost

end A5Q
