/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Verbatim copy of the definitions of `LP1FSpec/Outer.lean` (namespace `LP1FProof.D` instead of
`LP1FSpec.Outer`), so that the proof modules can be imported by `LP1FProof/Outer.lean`. The main
theorems in `LP1FProof/Outer.lean` use these proofs by definitional unfolding (`exact`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1EProof.Blocks
public import QuantumComputationSpecs.A5MProof.M.LP1FSpec.OuterData

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1FProof.D
open LP1Spec LP1ESpec LP1FSpec.Outer

/-- The program of the block: the fixed L-P1 translation of its kmx instructions. -/
def program : DynamicCircuit ℕ N := translate block

/-- The target register (28 bits, bit `j` = column `j + 1` of the outer matrix): q75, q77, q82, q25..q49. -/
def tW (j : Fin 28) : Wire N := wq (tgtQ.getD j 0)

/-- `S = ∑_q 2^q · #{true forms of column q}`. -/
def colSum (β : BitAssignment N) : ℕ :=
  (cols.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum).sum

/-- What the block adds to the target register: `⌊(S + K) / 2⌋`. -/
def addend (β : BitAssignment N) : ℕ := (colSum β + constK) / 2

/-- Data function of the block. -/
def g (β : BitAssignment N) : BitAssignment N :=
  regWrite tW ((regVal tW β + addend β) % 2 ^ 28) β

/-- Valid inputs: the 27 block ancillas are `0`. -/
def valid (β : BitAssignment N) : Prop := ∀ q ∈ ancQ, β (wq q) = 0

/-- Store variables written by the block: only `b0`. -/
def wr (v : ℕ) : Prop := v = 0

end LP1FProof.D
