/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Measurement of the interval certificate (variant 2) on cell cid 341 (row 79, m = 3, U ∈ [8257536,
8388608), |Y| ∈ [1, 131072], θ ≈ 0, margin 0.048576 ulp). Cell-constant expansion as in Cell279 (row
79 is the last row, `rowV 79 = 0`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Interval

@[expose] public section

open QuantumComputation.Specs

namespace LP2Spec.M40.Pf

theorem range80_split79 : List.range 80 = List.range 79 ++ [79] := by decide

theorem rowOf_79 (U : ℕ) (h1 : 7864320 ≤ U) : rowOf U = 79 := by
  unfold rowOf
  rw [show nRows = 80 from rfl, range80_split79, List.foldl_append, List.foldl_cons]
  have h79 : rowStart.getD 79 0 = 7864320 := by decide
  rw [if_pos (by omega)]
  rfl

theorem cellIndex_341 (U : ℕ) (h1 : 8257536 ≤ U) (h2 : U < 8388608) : cellIndex U = 341 := by
  unfold cellIndex
  rw [rowOf_79 U (by omega)]
  have e1 : rowOff.getD 79 0 = 338 := by decide
  have e2 : rowStart.getD 79 0 = 7864320 := by decide
  have e3 : rowW.getD 79 0 = 17 := by decide
  simp only [e1, e2, e3]
  omega

/-- window of row 79 (`rowV 79 = 0`, `zSrc 0 = [1, …, 16]`) -/
def zWin0 (U : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc k => acc + bitN U (k + 1) * 2 ^ k) 0

theorem zWin_0 (U : ℕ) : zWin U 0 = zWin0 U := rfl

/-- `gOut` with the constants of cell 341 (C0full 28, −C1 16, C2 16, rowV 0). -/
def gOut341 (U : ℕ) : ℤ :=
  let z := zWin0 U
  let acc1 : ℤ := -(16 : ℤ) + sdRows 16 (z / 2 ^ 6)
  Int.fdiv ((28 : ℤ) + outerRows acc1 z) 16

theorem gOut_341 (U : ℕ) (h1 : 8257536 ≤ U) (h2 : U < 8388608) : gOut U = gOut341 U := by
  unfold gOut gOut341
  rw [rowOf_79 U (by omega), cellIndex_341 U h1 h2]
  have e0 : cellC0.getD 341 0 = 28 := by decide +kernel
  have e1 : cellC1N.getD 341 0 = 16 := by decide +kernel
  have e2 : cellC2.getD 341 0 = 16 := by decide +kernel
  have e3 : rowV.getD 79 0 = 0 := by decide
  simp only [e0, e1, e2, e3, zWin_0]
  push_cast
  rfl

def z341 (A : ℕ) : ℕ := (((A : ℤ) + gOut341 (2 ^ 23 - A)) % 2 ^ 25).toNat

theorem z40_341 (A : ℕ) (h1 : 1 ≤ A) (h2 : A ≤ 131072) : z40 A = z341 A := by
  rw [z40_pos (by omega)]
  unfold zMag z341
  rw [if_neg (by omega), gOut_341 _ (by omega) (by omega)]

/-- pointwise test (spec `posCheck` with the cell-341 constants) -/
def posCheck341 (A : ℕ) : Bool :=
  let q := z341 A
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && ptOK A q

/-- interval test, pointwise part (cell-341 constants) -/
def iv2Pt341 (a b Qa Qb A : ℕ) : Bool := iv2Q a b Qa Qb A (z341 A)

theorem iv2Pt_341 (a b Qa Qb A : ℕ) (h1 : 1 ≤ A) (h2 : A ≤ 131072) :
    iv2Pt a b Qa Qb A = iv2Pt341 a b Qa Qb A := by
  unfold iv2Pt iv2Pt341; rw [z40_341 A h1 h2]

/-- an interval `[a, a + 2^d − 1]` inside cell 341 checked with `checkTree`. -/
theorem accurate_of_iv2_341 (a d Qa Qb : ℕ) (h1 : 1 ≤ a) (h2 : a + 2 ^ d ≤ 131073)
    (he : iv2Ends a (a + 2 ^ d - 1) Qa Qb = true)
    (ht : checkTree (iv2Pt341 a (a + 2 ^ d - 1) Qa Qb) d a = true) : ∀ y : Fin (2 ^ 25),
    (a : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ ((a + 2 ^ d - 1 : ℕ) : ℤ) →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  apply accurate_of_iv2 _ _ _ _ he
  intro A ha hb
  have := checkTree_spec _ d a ht (A - a) (by omega)
  rw [show a + (A - a) = A by omega] at this
  rw [iv2Pt_341 _ _ _ _ _ (by omega) (by omega)]
  exact this

end LP2Spec.M40.Pf
