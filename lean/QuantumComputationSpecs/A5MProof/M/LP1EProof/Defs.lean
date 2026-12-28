/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Verbatim copy of the definitions of `LP1ESpec/Blocks.lean` (namespace `LP1EProof.D` instead of
`LP1ESpec`), so that the proof modules can be imported by `LP1EProof/Blocks.lean`. The main theorems
in `LP1EProof/Blocks.lean` use these proofs by definitional unfolding (`exact`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.BAddC0
public import QuantumComputationSpecs.A5MProof.M.LP1ESpec.BarrelData
public import QuantumComputationSpecs.A5MProof.M.LP1ESpec.HornerData

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1EProof.D
open LP1Spec

/-- Number of wires (= qubits of the circuit). -/
abbrev N : ℕ := LP1Spec.BAddC0.N

/-- The wire of a kmb qubit number (every number used below is `< 108`, so `% N` never fires). -/
def wq (k : ℕ) : Wire N := ⟨k % N, Nat.mod_lt _ (by decide)⟩

/-- Controlled swap on basis states: if `β c = 1`, exchange the values of the wires `a` and `b`. -/
def cswap (c a b : Wire N) (β : BitAssignment N) : BitAssignment N :=
  if β c = 1 then fun w ↦ if w = a then β b else if w = b then β a else β w else β

/-- The bit `c ⊕ ⨁_{q ∈ qs} β q` of a form `(qs, c)`. -/
def formBit (β : BitAssignment N) (f : List ℕ × Bool) : ZMod 2 :=
  (f.1.map fun q ↦ β (wq q)).sum + (if f.2 then 1 else 0)

/-! ## `barrel_fwd` -/

namespace Barrel
open LP1ESpec.Barrel

/-- The program of the block: the fixed L-P1 translation of its kmx instructions. -/
def program : DynamicCircuit ℕ N := translate block

/-- Parity wires of the hosted control (`U[18], U[19], U[21], U[22]` = q18, q19, q21, q22). -/
def parQ : List ℕ := [18, 19, 21, 22]

/-- `lo_reg[0]` (q93), which hosts the stage-1 control during the block. -/
def lo0 : ℕ := 93

/-- `vfix`: `lo0 ^= 1 ⊕ parity(q18, q19, q21, q22)`. -/
def vfix (β : BitAssignment N) : BitAssignment N :=
  Function.update β (wq lo0) (β (wq lo0) + 1 + (parQ.map fun q ↦ β (wq q)).sum)

/-- One stage `(k, swaps)`: the controlled swaps of barrel positions, control = stage control `k`. -/
def stage (β : BitAssignment N) (st : ℕ × List (ℕ × ℕ)) : BitAssignment N :=
  st.2.foldl (fun β ab ↦
    cswap (wq (ctrlQ.getD st.1 0)) (wq (posQ.getD ab.1 0)) (wq (posQ.getD ab.2 0)) β) β

/-- **Data function of the block** (all inputs): `vfix`, the 53 controlled swaps of `net` in order,
`vfix` again.  Every other wire is unchanged; the swap temporary q83 stays `0`. -/
def g (β : BitAssignment N) : BitAssignment N := vfix (net.foldl stage (vfix β))

/-- **Valid inputs**: the swap temporary q83 is `0`.  All other wires are arbitrary. -/
def valid (β : BitAssignment N) : Prop := β (wq 83) = 0

/-- Store variables written by the block: only `b0` (the outcomes of immediately corrected measurements). -/
def wr (v : ℕ) : Prop := v = 0

end Barrel

/-! ## `horner_inner_fwd` -/

namespace Horner
open LP1ESpec.Horner

/-- The program of the block: the fixed L-P1 translation of its kmx instructions. -/
def program : DynamicCircuit ℕ N := translate block

/-- `lo_reg` (12 bits, bit 11 = q83). -/
def loW (j : Fin 12) : Wire N := wq (loQ.getD j 0)

/-- `hi_reg` (6 bits). -/
def hiW (j : Fin 6) : Wire N := wq (hiQ.getD j 0)

/-- What one pass adds to `lo`: `∑_j 2^j · (number of true forms in column j) + ⌊(number of true guard
forms) / 2⌋`. -/
def passAdd (β : BitAssignment N)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) : ℕ :=
  (p.1.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum).sum +
    (p.2.map fun f ↦ (formBit β f).val).sum / 2

/-- One pass: `lo ← (lo + passAdd) mod 2^12`. -/
def passStep (β : BitAssignment N)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) : BitAssignment N :=
  regWrite loW ((regVal loW β + passAdd β p) % 2 ^ 12) β

/-- **Data function of the block** (all inputs): the three passes in order, then
`hi ← (hi - lo[11]) mod 2^6` (control `lo_reg[11]` after the passes).
The form wires (z = q7..q16, C2 = q57, 63, 69, 70, 84, 85, 86) and every other wire are unchanged. -/
def g (β : BitAssignment N) : BitAssignment N :=
  let γ := passes.foldl passStep β
  regWrite hiW ((regVal hiW γ + 2 ^ 6 - (γ (loW 11)).val) % 2 ^ 6) γ

/-- **Valid inputs**: the 22 adder carries (`ancQ`) are `0`.  All other wires are arbitrary. -/
def valid (β : BitAssignment N) : Prop := ∀ q ∈ ancQ, β (wq q) = 0

/-- Store variables written by the block: only `b0`. -/
def wr (v : ℕ) : Prop := v = 0

end Horner

end LP1EProof.D
