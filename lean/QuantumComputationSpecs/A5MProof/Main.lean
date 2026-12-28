/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputation.Circuits.DynamicCircuit
public import QuantumComputation.Circuits.ResourceCounting
public import QuantumComputation.QuantumHoareLogic.CleanAncilla
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import QuantumComputationSpecs.A5MSpec.Prelude
public import QuantumComputationSpecs.A5MProof.M.A5Q.Solution
public import QuantumComputationSpecs.A5MSpec.CostProof

/-!
# Fixed-Point Arcsine (`arcsin`) Specification

Parameterized specification for reversible fixed-point arcsine
`|y⟩|b⟩|0⟩^⊗m ↦ |y⟩|(b + z(y)) mod 2^k⟩|0⟩^⊗m` (giving `|y⟩|0⟩|0⟩^⊗m ↦ |y⟩|z(y)⟩|0⟩^⊗m` when
`b = 0`), where both the input `y` and output `z(y)` are `k`-bit signed two's-complement
fixed-point numbers in `[-2, 2)` with `1` sign bit, `1` integer bit, and `k - 2` fractional bits
(`Q2.(k-2)` format, scale `2^(-(k-2))`), and `z(y)` approximates `arcsin(y)` within max absolute
error `≤ ε` over all valid inputs `y ∈ [-1, 1]`.

The resource metric is spacetime (`T count * qubits`) over Clifford + `T` with measurements, where
`qubits = 2 * p.k + arcsinAncillas p` is the total number of data and clean ancilla qubits.
`TOFF` gates are excluded, so each Toffoli is costed by its Clifford + `T` construction, such as
`4` `T` gates with an ancilla and a measurement (C. Jones, Phys. Rev. A 87, 022328 (2013)).
-/

@[expose] public section

namespace QuantumComputation.Specs

open Operator

-- The official definitions before the holes (official lines 45-98: `ArcsinPrec` …
-- `Arcsin.Var`) are in `QuantumComputationSpecs.A5MSpec.Prelude`, byte for byte.

open Arcsin (Var)
open Arcsin.Var (v)

/-- Number of clean ancilla qubits `arcsinProgram` uses at precision `p`. -/
noncomputable abbrev arcsinAncillas (p : ArcsinPrec) : ℕ := A5Q.arcsinAncillas p

/-- Parameterized `arcsin` circuit on `2 * p.k` data wires `rData` (`p.k` output wires `b`
followed by `p.k` input wires `y`, matching `finProdFinEquiv`) and `arcsinAncillas p` clean
ancilla wires `rAnc`. -/
noncomputable abbrev arcsinProgram {n : ℕ} (p : ArcsinPrec)
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (arcsinAncillas p) n) : DynamicCircuit Var n :=
  A5Q.arcsinProgram p rData rAnc

/-- Parameterized correctness theorem: when `3 ≤ p.k` and `1 / 2^(p.k - 1) ≤ p.eps` (at least
half-ULP `(1/2) · 2^(-(p.k - 2))` grid resolution), there exists an output table `z` whose values
on all valid inputs `y ∈ arcsinValidInputs p.k` approximate `arcsin(y)` within max absolute
error `≤ p.eps`, and `arcsinProgram p` realizes `arcsinTableUnitary z` as an exact clean subroutine
across all disjoint register placements. -/
theorem arcsin_correctness (p : ArcsinPrec)
    (hk : 3 ≤ p.k) (hε : 1 / (2 : ℝ) ^ (p.k - 1) ≤ p.eps) :
    ∃ z : Fin (2 ^ p.k) → Fin (2 ^ p.k),
      (∀ y ∈ arcsinValidInputs p.k, SatisfiesArcsinAbsError p.eps y (z y)) ∧
      ∀ {n : ℕ}
        (rData : QRegister (2 * p.k) n)
        (rAnc : QRegister (arcsinAncillas p) n)
        (hdisj : rData.DisjointWires rAnc),
        RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary z)
          (arcsinProgram p rData rAnc).compile := by
  exact A5Q.arcsin_correctness p hk hε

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

/-!
## Spacetime Cost Theorem

The cost theorem forbids primitive `TOFF` gates (so every Toffoli must be decomposed into
Clifford + `T` + measurements) and bounds `arcsinSpacetime` (`T count * qubits`) by a closed `ℕ`
constant at `ArcsinPrec.k25`.
-/

/-- `arcsinProgram p` uses no primitive `TOFF` gates and has spacetime cost at most `cost` across
all register placements. -/
def SatisfiesArcsinSpacetimeBound (p : ArcsinPrec) (cost : ℕ) : Prop :=
  ∀ {n : ℕ}
    (rData : QRegister (2 * p.k) n)
    (rAnc : QRegister (arcsinAncillas p) n),
    (arcsinProgram p rData rAnc).count PrimitiveGate.TOFF = 0 ∧
      arcsinSpacetime p rData rAnc ≤ cost

/-- Claimed spacetime cost bound for `arcsinProgram .k25`. -/
def arcsinK25ConstCost : ℕ := 491616

theorem arcsin_k25_const_cost :
    SatisfiesArcsinSpacetimeBound .k25 arcsinK25ConstCost := by
  exact A5MSpec.CostProof.a5q_cost

end QuantumComputation.Specs
