/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Cell-constant expansion for the tight cell cid 279 (row 65, m = 4, U ∈ [3407872, 3473408), |Y| ∈
[4915201, 4980736]). `gOut279` is `gOut` with `rowOf` (80-row linear fold), `cellIndex` and the
`Array.getD` lookups replaced by the constants of cell 279; `gOut_279` proves they agree on the
whole cell (symbolic U). The constants are not trusted: `gOut_279` is a proof.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Sound

@[expose] public section

open QuantumComputation.Specs

namespace LP2Spec.M40.Pf

theorem foldl_last_none (p : ℕ → Prop) [DecidablePred p] :
    ∀ (l : List ℕ) (acc : ℕ), (∀ i ∈ l, ¬ p i) →
      l.foldl (fun acc i => if p i then i else acc) acc = acc := by
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons a l ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [if_neg (h a (by simp))]
    exact ih acc (fun i hi => h i (by simp [hi]))

theorem range80_split : List.range 80 = List.range 65 ++ 65 :: List.range' 66 14 := by decide

theorem rowStart_tail : ∀ i ∈ List.range' 66 14, 4194304 ≤ rowStart.getD i 0 := by decide

/-- `rowOf` on row 65 (`U ∈ [3145728, 4194304)`), symbolic in `U`. -/
theorem rowOf_65 (U : ℕ) (h1 : 3145728 ≤ U) (h2 : U < 4194304) : rowOf U = 65 := by
  unfold rowOf
  rw [show nRows = 80 from rfl, range80_split, List.foldl_append, List.foldl_cons]
  have h65 : rowStart.getD 65 0 = 3145728 := by decide
  rw [if_pos (by omega)]
  apply foldl_last_none (fun i => rowStart.getD i 0 ≤ U)
  intro i hi
  have := rowStart_tail i hi
  omega

theorem cellIndex_279 (U : ℕ) (h1 : 3407872 ≤ U) (h2 : U < 3473408) : cellIndex U = 279 := by
  unfold cellIndex
  rw [rowOf_65 U (by omega) (by omega)]
  have e1 : rowOff.getD 65 0 = 275 := by decide
  have e2 : rowStart.getD 65 0 = 3145728 := by decide
  have e3 : rowW.getD 65 0 = 16 := by decide
  simp only [e1, e2, e3]
  omega

/-- window of row 65 (`rowV 65 = 1`, `zSrc 1 = [0, …, 15]`) -/
def zWin1 (U : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc k => acc + bitN U k * 2 ^ k) 0

theorem zWin_1 (U : ℕ) : zWin U 1 = zWin1 U := rfl

/-- `gOut` with the constants of cell 279 (C0full 5505836, −C1 62486, C2 576, rowV 1). -/
def gOut279 (U : ℕ) : ℤ :=
  let z := zWin1 U
  let acc1 : ℤ := -(62486 : ℤ) + sdRows 576 (z / 2 ^ 6)
  Int.fdiv ((5505836 : ℤ) + outerRows acc1 z) 16

theorem gOut_279 (U : ℕ) (h1 : 3407872 ≤ U) (h2 : U < 3473408) : gOut U = gOut279 U := by
  unfold gOut gOut279
  rw [rowOf_65 U (by omega) (by omega), cellIndex_279 U h1 h2]
  have e0 : cellC0.getD 279 0 = 5505836 := by decide +kernel
  have e1 : cellC1N.getD 279 0 = 62486 := by decide +kernel
  have e2 : cellC2.getD 279 0 = 576 := by decide +kernel
  have e3 : rowV.getD 65 0 = 1 := by decide
  simp only [e0, e1, e2, e3, zWin_1]
  push_cast
  rfl

/-- the per-magnitude test with the cell-279 constants -/
def posCheck279 (A : ℕ) : Bool :=
  let q := (((A : ℤ) + gOut279 (2 ^ 23 - A)) % 2 ^ 25).toNat
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && ptOK A q

theorem posCheck_279 (A : ℕ) (h1 : 4915201 ≤ A) (h2 : A ≤ 4980736) :
    posCheck A = posCheck279 A := by
  unfold posCheck posCheck279
  rw [z40_pos (by omega)]
  unfold zMag
  rw [if_neg (by omega), gOut_279 _ (by omega) (by omega)]

/-- a block of `n` magnitudes passing `posCheck279` inside the cell passes `posCheck`. -/
theorem posCheck_of_279 (lo n : ℕ) (h1 : 4915201 ≤ lo) (h2 : lo + n ≤ 4980737)
    (h : ∀ j, j < n → posCheck279 (lo + j) = true) : ∀ j, j < n → posCheck (lo + j) = true := by
  intro j hj
  rw [posCheck_279 _ (by omega) (by omega)]
  exact h j hj

/-- unfolded `AccurateOn lo (lo + n - 1)` from `posCheck` on the range. -/
theorem accurate_of_posCheck (lo n : ℕ) (h0 : 1 ≤ lo)
    (h : ∀ j, j < n → posCheck (lo + j) = true) : ∀ y : Fin (2 ^ 25),
    (lo : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ (lo : ℤ) + n - 1 →
      QuantumComputation.Specs.SatisfiesArcsinAbsError
        QuantumComputation.Specs.ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  have hc := h (A - lo) (by omega)
  rw [show lo + (A - lo) = A by omega] at hc
  exact posCheck_sound' A hc y (by rw [hA]) (by rw [hA])

end LP2Spec.M40.Pf

namespace LP2Spec.M40.Pf

theorem tree16 (f : ℕ → Bool) (lo : ℕ)
    (h : ∀ k, k < 16 → LP2Spec.M40.checkTree f 6 (lo + 64 * k) = true) :
    ∀ j, j < 1024 → f (lo + j) = true := by
  intro j hj
  have := LP2Spec.M40.checkTree_spec f 6 (lo + 64 * (j / 64)) (h (j / 64) (by omega)) (j % 64)
    (by omega)
  rwa [show lo + 64 * (j / 64) + j % 64 = lo + j by omega] at this

theorem tree16' (f : ℕ → Bool) (lo : ℕ)
    (h0 : LP2Spec.M40.checkTree f 6 (lo + 64 * 0) = true)
    (h1 : LP2Spec.M40.checkTree f 6 (lo + 64 * 1) = true)
    (h2 : LP2Spec.M40.checkTree f 6 (lo + 64 * 2) = true)
    (h3 : LP2Spec.M40.checkTree f 6 (lo + 64 * 3) = true)
    (h4 : LP2Spec.M40.checkTree f 6 (lo + 64 * 4) = true)
    (h5 : LP2Spec.M40.checkTree f 6 (lo + 64 * 5) = true)
    (h6 : LP2Spec.M40.checkTree f 6 (lo + 64 * 6) = true)
    (h7 : LP2Spec.M40.checkTree f 6 (lo + 64 * 7) = true)
    (h8 : LP2Spec.M40.checkTree f 6 (lo + 64 * 8) = true)
    (h9 : LP2Spec.M40.checkTree f 6 (lo + 64 * 9) = true)
    (h10 : LP2Spec.M40.checkTree f 6 (lo + 64 * 10) = true)
    (h11 : LP2Spec.M40.checkTree f 6 (lo + 64 * 11) = true)
    (h12 : LP2Spec.M40.checkTree f 6 (lo + 64 * 12) = true)
    (h13 : LP2Spec.M40.checkTree f 6 (lo + 64 * 13) = true)
    (h14 : LP2Spec.M40.checkTree f 6 (lo + 64 * 14) = true)
    (h15 : LP2Spec.M40.checkTree f 6 (lo + 64 * 15) = true) :
    ∀ j, j < 1024 → f (lo + j) = true := by
  apply tree16
  intro k hk
  interval_cases k <;> assumption

end LP2Spec.M40.Pf
