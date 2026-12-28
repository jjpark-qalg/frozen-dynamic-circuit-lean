/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Generic cell-constant expansion of the integer model evaluation and glue from kernel block checks to
the `AccurateOn`. Proof-side file (not part of any statement). `gOutC c0 c1n c2 src` is `gOut` with
`rowOf`, `cellIndex` and the table lookups replaced by the arguments (cell constants, window source
bits); per cell a theorem proves it equals `gOut` on the whole cell (the constants are not trusted).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Cell279
public import QuantumComputationSpecs.A5MSpec.M.G7Near1.Sound
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40.Ev

namespace LP2Spec.M40.D1

/-- 16-bit window with an explicit source-bit list (`zSrc v` as a list literal). -/
def zWinL (src : List ℕ) (U : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc k => acc + bitN U (src.getD k 0) * 2 ^ k) 0

/-- `gOut` with cell constants (C0full, −C1, C2) and window source bits as arguments. -/
def gOutC (c0 c1n c2 : ℕ) (src : List ℕ) (U : ℕ) : ℤ :=
  let z := zWinL src U
  let acc1 : ℤ := -(c1n : ℤ) + sdRows c2 (z / 2 ^ 6)
  Int.fdiv ((c0 : ℤ) + outerRows acc1 z) 16

/-- model output for `+A` with cell constants -/
def zC (c0 c1n c2 : ℕ) (src : List ℕ) (A : ℕ) : ℕ :=
  (((A : ℤ) + gOutC c0 c1n c2 src (2 ^ 23 - A)) % 2 ^ 25).toNat

/-- `posCheck` (sine 7/6 terms) with cell constants -/
def posCheckC (c0 c1n c2 : ℕ) (src : List ℕ) (A : ℕ) : Bool :=
  let q := zC c0 c1n c2 src A
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && ptOK A q

/-- `G7.posCheckS` (sine 11/8 terms + π branch) with cell constants -/
def posCheckSC (c0 c1n c2 : ℕ) (src : List ℕ) (A : ℕ) : Bool :=
  let q := zC c0 c1n c2 src A
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && G7.okT A q

theorem posCheck_C (c0 c1n c2 : ℕ) (src : List ℕ) (clo chi : ℕ) (h1 : 1 ≤ clo) (h2 : chi ≤ 8388608)
    (hg : ∀ U, 8388608 - chi ≤ U → U ≤ 8388608 - clo → gOut U = gOutC c0 c1n c2 src U)
    (A : ℕ) (hA1 : clo ≤ A) (hA2 : A ≤ chi) : posCheck A = posCheckC c0 c1n c2 src A := by
  unfold posCheck posCheckC zC
  rw [Pf.z40_pos (by omega)]
  unfold zMag
  rw [if_neg (by omega), hg _ (by omega) (by omega)]

theorem posCheckS_C (c0 c1n c2 : ℕ) (src : List ℕ) (clo chi : ℕ) (h1 : 1 ≤ clo) (h2 : chi ≤ 8388608)
    (hg : ∀ U, 8388608 - chi ≤ U → U ≤ 8388608 - clo → gOut U = gOutC c0 c1n c2 src U)
    (A : ℕ) (hA1 : clo ≤ A) (hA2 : A ≤ chi) : G7.posCheckS A = posCheckSC c0 c1n c2 src A := by
  unfold G7.posCheckS posCheckSC zC
  rw [Pf.z40_pos (by omega)]
  unfold zMag
  rw [if_neg (by omega), hg _ (by omega) (by omega)]

/-- `n` magnitudes from `lo` inside the cell `[clo, chi]` passing `posCheckC` give `AccurateOn`. -/
theorem accurateOn_P (c0 c1n c2 : ℕ) (src : List ℕ) (clo chi : ℕ) (h1 : 1 ≤ clo) (h2 : chi ≤ 8388608)
    (hg : ∀ U, 8388608 - chi ≤ U → U ≤ 8388608 - clo → gOut U = gOutC c0 c1n c2 src U)
    (lo n : ℕ) (hlo : clo ≤ lo) (hhi : lo + n ≤ chi + 1) (lo' hi : ℤ) (e1 : lo' = (lo : ℤ))
    (e2 : hi = (lo : ℤ) + (n : ℤ) - 1)
    (h : ∀ j, j < n → posCheckC c0 c1n c2 src (lo + j) = true) : AccurateOn lo' hi := by
  subst e1 e2
  intro y hl hh
  exact Pf.accurate_of_posCheck lo n (by omega) (fun j hj => by
    rw [posCheck_C c0 c1n c2 src clo chi h1 h2 hg (lo + j) (by omega) (by omega)]
    exact h j hj) y hl hh

/-- the same with `posCheckSC`. -/
theorem accurateOn_S (c0 c1n c2 : ℕ) (src : List ℕ) (clo chi : ℕ) (h1 : 1 ≤ clo) (h2 : chi ≤ 8388608)
    (hg : ∀ U, 8388608 - chi ≤ U → U ≤ 8388608 - clo → gOut U = gOutC c0 c1n c2 src U)
    (lo n : ℕ) (hlo : clo ≤ lo) (hhi : lo + n ≤ chi + 1) (lo' hi : ℤ) (e1 : lo' = (lo : ℤ))
    (e2 : hi = (lo : ℤ) + (n : ℤ) - 1)
    (h : ∀ j, j < n → posCheckSC c0 c1n c2 src (lo + j) = true) : AccurateOn lo' hi := by
  subst e1 e2
  intro y hl hh
  exact G7.accurate_of_posCheckS lo n (fun j hj => by
    rw [posCheckS_C c0 c1n c2 src clo chi h1 h2 hg (lo + j) (by omega) (by omega)]
    exact h j hj) y hl hh

/-- chain two adjacent ranges (`b' = b + 1`). -/
theorem union' {a b b' c : ℤ} (h1 : AccurateOn a b) (h2 : AccurateOn b' c) (hb : b' = b + 1) :
    AccurateOn a c := by
  subst hb
  exact accurateOn_union h1 h2

/-- `rowOf` on row `r`, from the split of `List.range 80` at `r` and the later row starts. -/
theorem rowOf_gen (r t U E : ℕ) (hs : List.range 80 = List.range r ++ r :: List.range' (r + 1) t)
    (h1 : rowStart.getD r 0 ≤ U) (ht : ∀ i ∈ List.range' (r + 1) t, E ≤ rowStart.getD i 0)
    (h2 : U < E) : rowOf U = r := by
  unfold rowOf
  rw [show nRows = 80 from rfl, hs, List.foldl_append, List.foldl_cons, if_pos h1]
  apply Pf.foldl_last_none (fun i => rowStart.getD i 0 ≤ U)
  intro i hi
  have := ht i hi
  omega

/-! ## Y = 0 -/

theorem z40Fin_zero : z40Fin 0 = 0 := by decide

/-- the single input with `|Y| = 0`. -/
theorem accurate_zero : AccurateOn 0 0 := by
  intro y _ hh
  have h0 : twosCompInt y = 0 := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  have hy : y = 0 := by
    rw [twosCompInt_25] at h0
    have hlt := y.isLt
    apply Fin.ext
    by_cases h : y.val < 2 ^ 24
    · rw [if_pos h] at h0; simp only [Fin.val_zero] at *; omega
    · rw [if_neg h] at h0; omega
  subst hy
  unfold SatisfiesArcsinAbsError
  rw [z40Fin_zero, twosCompFixed_25, twosCompInt_25]
  have he : (0 : ℝ) ≤ ArcsinPrec.k25.eps := by
    rw [show ArcsinPrec.k25.eps = (1.25e-7 : ℝ) from rfl]; norm_num
  simpa using he

end LP2Spec.M40.D1

#print axioms LP2Spec.M40.D1.accurate_zero
#print axioms LP2Spec.M40.D1.z40Fin_zero
#print axioms LP2Spec.M40.D1.accurateOn_P
#print axioms LP2Spec.M40.D1.accurateOn_S
#print axioms LP2Spec.M40.D1.rowOf_gen
