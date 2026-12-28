/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The integer model `z40` of the circuit's arcsine table.  This file does not mention the circuit.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Table

@[expose] public section

/-! # Integer model `z40` (computable)

For a 25-bit input `y` (two's complement, `Q2.23`): `A = |Y|` (`absY`), `U = 2^23 - A`,
`zMag A = A + gOut U` (and `zMag 0 = 0`, the Y = 0 flag path), output `z40 y = zMag A` for `y < 2^24`
and `-(zMag A) mod 2^25` otherwise.  `gOut U` is the evaluation of the cell:
`zout = (C0full + outer_rows(C1 + sd_rows(C2, zi), zo)) >> 4` with `zo = z` (16-bit window), `zi = z >> 6`. -/

namespace LP2Spec.M40

/-- bit `i` of `x` -/
def bitN (x i : ℕ) : ℕ := x / 2 ^ i % 2

/-- reduce into `Fin (2 ^ W)` -/
def toFin (W x : ℕ) : Fin (2 ^ W) := ⟨x % 2 ^ W, Nat.mod_lt _ (by positivity)⟩

/-- row of U (U < 2^23): the last row whose start is ≤ U (linear fold) -/
def rowOf (U : ℕ) : ℕ :=
  (List.range nRows).foldl (fun acc i => if rowStart.getD i 0 ≤ U then i else acc) 0

/-- cell index of U: `rowOff r + (U - rowStart r) / 2^(rowW r)` -/
def cellIndex (U : ℕ) : ℕ :=
  let r := rowOf U
  rowOff.getD r 0 + (U - rowStart.getD r 0) / 2 ^ (rowW.getD r 0)

/-- 16-bit window `z` of U after the barrel with control `v` -/
def zWin (U v : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc k => acc + bitN U ((zSrc.getD v #[]).getD k 0) * 2 ^ k) 0

/-- inner digit rows (10 rows; rows 7, 8, 9 use exact negation; 7 guard bits), `a = C2` -/
def sdRows (a z : ℕ) : ℤ :=
  let rows := (List.range 10).foldl (fun (acc : ℤ) i =>
      let t : ℤ := ((a / 2 ^ (10 - i) : ℕ) : ℤ)
      let bi := bitN z i
      let term : ℤ := if bi = 1 then t else -t - 1
      let ex : ℤ := if i = 7 ∨ i = 8 ∨ i = 9 then 1 - (bi : ℤ) else 0
      acc + term + ex) 0
  let gs := (List.range 7).foldl (fun acc i => acc + ((bitN a (9 - i) ^^^ bitN z i) ^^^ 1)) 0
  rows + ((gs / 2 : ℕ) : ℤ)

/-- outer digit rows (16 rows): `t_i = floor(A / 2^(15 - i))` -/
def outerRows (A : ℤ) (z : ℕ) : ℤ :=
  (List.range 16).foldl (fun (acc : ℤ) i =>
      let t : ℤ := Int.fdiv A (2 ^ (15 - i))
      acc + (if bitN z i = 1 then t else -t - 1)) 0

/-- the cell evaluation `zout(U) = floor((C0full + outerRows(C1 + sdRows(C2, zi), zo)) / 16)` -/
def gOut (U : ℕ) : ℤ :=
  let r := rowOf U
  let c := cellIndex U
  let z := zWin U (rowV.getD r 0)
  let acc1 : ℤ := -(cellC1N.getD c 0 : ℤ) + sdRows (cellC2.getD c 0) (z / 2 ^ 6)
  Int.fdiv ((cellC0.getD c 0 : ℤ) + outerRows acc1 z) 16

/-- model output for `+A` (units 2^-23), `A = |Y| ≤ 2^23`; `zMag 0 = 0` -/
def zMag (A : ℕ) : ℤ := if A = 0 then 0 else (A : ℤ) + gOut (2 ^ 23 - A)

/-- `|Y|` of a 25-bit two's-complement code `y < 2^25` -/
def absY (y : ℕ) : ℕ := if y < 2 ^ 24 then y else 2 ^ 25 - y

/-- the integer model on 25-bit codes: sign-magnitude, `z(Y) = sgn(Y) zMag |Y|` mod 2^25 -/
def z40 (y : ℕ) : ℕ :=
  let m := zMag (absY y)
  if y < 2 ^ 24 then (m % 2 ^ 25).toNat else ((-m) % 2 ^ 25).toNat

/-- the integer model as an output table `Fin (2^25) → Fin (2^25)` (the `z` of `arcsin_correctness`) -/
def z40Fin (y : Fin (2 ^ 25)) : Fin (2 ^ 25) := toFin 25 (z40 y.val)

end LP2Spec.M40
