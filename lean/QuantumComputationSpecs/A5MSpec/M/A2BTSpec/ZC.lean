/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The **total output table `zC`** of the integer model. `G4BrSpec/Reg.lean` (`zReg`) is imported
and left unchanged.

That the circuit realizes `zC` is NOT a fact of this file: it is the content of the main theorems of
branch `Full_` (`Full.lean`).

`zC` is the register-level model `G4BrSpec.zReg` with ONE change, on the flag path only. In the
circuit one bit of the barrel control `v` has no qubit of its own: around the barrel the wire
`lo_reg[0]` is turned into `1 ⊕ lo_reg[0] ⊕ U18 ⊕ U19 ⊕ U21 ⊕ U22` and used as bit 1 of `v`. On the
flag path nothing is loaded, `lo_reg[0]` holds bit 0 of `KPRE` (`= 1`, `#guard` in `Check.lean`), so
the barrel control is `v = 2 · (U18 ⊕ U19 ⊕ U21 ⊕ U22)` (`v` has 4 bits; the other three have their
own qubits, which stay 0 on the flag path).
* On a valid input the flag is set only for `Y = 0`, where `U[22..0] = 0`: `v = 0`, as in `zReg`.
* On an invalid input (`2^23 < |Y| ≤ 2^24`) the flag is always set and `U[22..0]` is arbitrary: `v ∈
  {0, 2}`. The `zReg` continues with `v = 0` there (its header: "a choice of this file, not measured
  against the circuit"), and differs from the circuit table on 190,272 invalid codes. Everything
  else (front-end register `uReg`, `flag`, `uLow`, loaded word `wordOf`, the evaluation `evalReg`
  with its 12-bit / 6-bit wraps, sign handling) is the `G4BrSpec` definition, reused.

`zC` is not defined from the circuit (`body` does not occur in this file), and not from `z40Fin`:
both equalities are main theorems of `Full.lean`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G4BrSpec.Reg

@[expose] public section

namespace A2BTSpec

open LP2Spec.M40 (bitN rowOf rowV absY toFin)
open G4BrSpec (flag uLow wordOf evalReg)

/-- parity of the bits 18, 19, 21, 22 of `U` (selected from `U[17..22]`). -/
def parU (U : ℕ) : ℕ := (bitN U 18 + bitN U 19 + bitN U 21 + bitN U 22) % 2

/-- barrel control of the circuit: `rowV` of the row of `U`, or `2 · parU U` on the flag path. -/
def vOfC (A : ℕ) : ℕ := if flag A = 1 then 2 * parU (uLow A) else rowV.getD (rowOf (uLow A)) 0

/-- circuit-level output for `+A` (units 2^-23), `A = |Y| ≤ 2^24`: `A + evalReg`. -/
def zCMag (A : ℕ) : ℤ := (A : ℤ) + evalReg (uLow A) (vOfC A) (wordOf A)

/-- the integer model on 25-bit two's-complement codes (odd symmetry for negative codes), mod 2^25. -/
def zCNat (y : ℕ) : ℕ :=
  let m := zCMag (absY y)
  if y < 2 ^ 24 then (m % 2 ^ 25).toNat else ((-m) % 2 ^ 25).toNat

/-- **`zC`**: the total output table `Fin (2^25) → Fin (2^25)` (all 2^25 codes, valid or not). -/
def zC (y : Fin (2 ^ 25)) : Fin (2 ^ 25) := toFin 25 (zCNat y.val)

end A2BTSpec
