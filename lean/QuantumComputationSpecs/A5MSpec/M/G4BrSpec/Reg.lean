/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Register-level arithmetic model `zReg` of the circuit's table.  That the circuit realizes the table is
proved elsewhere (`A2BTProof/Full.lean`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G4BrSpec.Words

@[expose] public section

set_option linter.style.longLine false

/-! # Register-level arithmetic model `zReg` (computable)

Register-level evaluation: the cell's load word is decoded with the register semantics
(lo register = word field xor `KPRE`, wraps mod `2^12` when `-MCONST` and the inner rows are added; the lo sign
bit is borrowed from the 6-bit hi register, mod `2^6`; the sign of `acc1` above the hi register is the constant
`-2^17`), then evaluated with the same window, inner rows and outer rows as the integer model
(`LP2Spec.M40.zWin`, `sdRows`, `outerRows`).

Front end: `U = 2^23 - |Y|` in a 24-bit register; bit 23 is the flag
(for `|Y| ≤ 2^23` it is set iff `Y = 0`).  Flag set: nothing is loaded (word 0, so the lo register holds
`KPRE`), barrel control `v = 0`.  The output adds `|Y|` (`z = Y + sgn(Y) g(|Y|)`), negative codes by odd
symmetry.  Outside the valid inputs (`|Y| > 2^23`) the
table is not specified; here the 24-bit register arithmetic is simply continued (a choice of this file, not measured against the circuit). -/

namespace G4BrSpec

open LP2Spec.M40 (rowOf cellIndex zWin rowV sdRows outerRows absY toFin)

/-- word field `C0` (23 bits at offset 0) -/
def wC0 (w : ℕ) : ℕ := w % 2 ^ 23

/-- word field `C0_frac` (2 bits at offset 23, stored `>> 2`) -/
def wC0f (w : ℕ) : ℕ := (w / 2 ^ 23 % 2 ^ 2) * 2 ^ 2

/-- lo register after the `KPRE` pre-set (12 bits at offset 25, xor `KPRE`) -/
def wLo (w : ℕ) : ℕ := (w / 2 ^ 25 % 2 ^ 12) ^^^ kpre

/-- hi register (6 bits at offset 37) -/
def wHi (w : ℕ) : ℕ := w / 2 ^ 37 % 2 ^ 6

/-- word field `C2` (7 bits at offset 43, stored `>> 3`) -/
def wC2 (w : ℕ) : ℕ := (w / 2 ^ 43 % 2 ^ 7) * 2 ^ 3

/-- lo register value after `-MCONST` and the inner rows `sdRows (C2) zi` are added: 12-bit wrap -/
def loReg (w zi : ℕ) : ℕ := (((wLo w : ℤ) + (mconstNeg : ℤ) + sdRows (wC2 w) zi) % 2 ^ 12).toNat

/-- sign bit (bit 11) of the lo register -/
def loNeg (w zi : ℕ) : ℕ := if 2 ^ 11 ≤ loReg w zi then 1 else 0

/-- hi register after the borrow of the lo sign bit: 6-bit wrap -/
def hiReg (w zi : ℕ) : ℕ := (((wHi w : ℤ) - (loNeg w zi : ℤ)) % 2 ^ 6).toNat

/-- register-level `acc1`: constant sign `-2^17`, hi register (6 bits), low 11 bits of the lo register -/
def acc1Reg (w zi : ℕ) : ℤ :=
  -(2 ^ 17 : ℤ) + (hiReg w zi : ℤ) * 2 ^ 11 + ((loReg w zi % 2 ^ 11 : ℕ) : ℤ)

/-- register-level evaluation of the 23 low bits `U` with barrel control `v` and word `w`:
`floor(((C0 << 4) + C0f + outer_rows(acc1, z)) / 16)` with `z` the 16-bit window, `zi = z >> 6` -/
def evalReg (U v w : ℕ) : ℤ :=
  let z := zWin U v
  Int.fdiv (((wC0 w * 2 ^ 4 + wC0f w : ℕ) : ℤ) + outerRows (acc1Reg w (z / 2 ^ 6)) z) 16

/-- the 24-bit front-end register `U = 2^23 - A` (mod `2^24`) for `A = |Y|` -/
def uReg (A : ℕ) : ℕ := (2 ^ 24 + 2 ^ 23 - A) % 2 ^ 24

/-- flag = bit 23 of the front-end register (for `A ≤ 2^23`: set iff `A = 0`) -/
def flag (A : ℕ) : ℕ := uReg A / 2 ^ 23

/-- the 23 low bits `U[22..0]` of the front-end register -/
def uLow (A : ℕ) : ℕ := uReg A % 2 ^ 23

/-- loaded word: the word of the cell of `U`, or 0 on the flag path -/
def wordOf (A : ℕ) : ℕ := if flag A = 1 then 0 else cellWord.getD (cellIndex (uLow A)) 0

/-- barrel control: `rowV` of the row of `U`, or 0 on the flag path -/
def vOf (A : ℕ) : ℕ := if flag A = 1 then 0 else rowV.getD (rowOf (uLow A)) 0

/-- register-level output for `+A` (units 2^-23), `A = |Y|`: `A + evalReg` -/
def zRegMag (A : ℕ) : ℤ := (A : ℤ) + evalReg (uLow A) (vOf A) (wordOf A)

/-- the register-level model on 25-bit two's-complement codes: `b += z` mod 2^25, odd symmetry for negative codes -/
def zReg (y : ℕ) : ℕ :=
  let m := zRegMag (absY y)
  if y < 2 ^ 24 then (m % 2 ^ 25).toNat else ((-m) % 2 ^ 25).toNat

/-- `zReg` as an output table `Fin (2^25) → Fin (2^25)` -/
def zRegFin (y : Fin (2 ^ 25)) : Fin (2 ^ 25) := toFin 25 (zReg y.val)

end G4BrSpec
