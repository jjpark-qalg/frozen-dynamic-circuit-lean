/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Symbolic structure of cell 334 (row 77, U ∈ [7471104, 7536640), |Y| ∈ [851969, 917504]). No model
point is evaluated here: every lemma is symbolic in `U` (or in `j`, `d`).
- row selection, cell index, table constants (`rowOf_77`, `cellIndex_334`, `gOut_334`)
- the 16-bit window is `U mod 2^16` (`zWin1_eq`), i.e. `z = u = 64 j + d`
- the outer digit rows split into a low part (bits 0..5 of `z`, divisors 2^10..2^15) and a high part
  (bits 6..15), and the low part is the fixed bit sum `lowL d` whenever `M ∈ [−2048, −1025]`
- `256 lowL d + 23 d ∈ [−455, 368]` for all `d < 64` (symbolic, `omega` on the bits of `d`)
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Cell279

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs

namespace LP2Spec.M40.C

open LP2Spec.M40.Pf

theorem range80_split77 : List.range 80 = List.range 77 ++ 77 :: List.range' 78 2 := by decide

theorem rowStart_tail77 : ∀ i ∈ List.range' 78 2, 7536640 ≤ rowStart.getD i 0 := by decide

/-- `rowOf` on cell 334, symbolic in `U`. -/
theorem rowOf_77 (U : ℕ) (h1 : 7471104 ≤ U) (h2 : U < 7536640) : rowOf U = 77 := by
  unfold rowOf
  rw [show nRows = 80 from rfl, range80_split77, List.foldl_append, List.foldl_cons]
  have h77 : rowStart.getD 77 0 = 7471104 := by decide
  rw [if_pos (by omega)]
  apply foldl_last_none (fun i => rowStart.getD i 0 ≤ U)
  intro i hi
  have := rowStart_tail77 i hi
  omega

theorem cellIndex_334 (U : ℕ) (h1 : 7471104 ≤ U) (h2 : U < 7536640) : cellIndex U = 334 := by
  unfold cellIndex
  rw [rowOf_77 U h1 h2]
  have e1 : rowOff.getD 77 0 = 334 := by decide
  have e2 : rowStart.getD 77 0 = 7471104 := by decide
  have e3 : rowW.getD 77 0 = 16 := by decide
  simp only [e1, e2, e3]
  omega

/-- `gOut` with the constants of cell 334 (C0full 26388, −C1 1470, C2 56, rowV 1). -/
def gOut334 (U : ℕ) : ℤ :=
  let z := zWin1 U
  let acc1 : ℤ := -(1470 : ℤ) + sdRows 56 (z / 2 ^ 6)
  Int.fdiv ((26388 : ℤ) + outerRows acc1 z) 16

theorem gOut_334 (U : ℕ) (h1 : 7471104 ≤ U) (h2 : U < 7536640) : gOut U = gOut334 U := by
  unfold gOut gOut334
  rw [rowOf_77 U h1 h2, cellIndex_334 U h1 h2]
  have e0 : cellC0.getD 334 0 = 26388 := by decide +kernel
  have e1 : cellC1N.getD 334 0 = 1470 := by decide +kernel
  have e2 : cellC2.getD 334 0 = 56 := by decide +kernel
  have e3 : rowV.getD 77 0 = 1 := by decide
  simp only [e0, e1, e2, e3, zWin_1]
  push_cast
  rfl

/-- the window of `rowV = 1` is `U mod 2^16` (symbolic). -/
theorem zWin1_eq (U : ℕ) : zWin1 U = U % 65536 := by
  simp only [zWin1, bitN, List.range, List.range.loop, List.foldl]
  omega

/-- one outer digit row term -/
def oT (M : ℤ) (b : ℕ) (k : ℕ) : ℤ := if b = 1 then Int.fdiv M (2 ^ k) else -Int.fdiv M (2 ^ k) - 1

/-- high part of the outer rows: bits `k = 0..9` of `j` (= bits 6..15 of `z`), divisors `2^(9-k)` -/
def outerHi (M : ℤ) (j : ℕ) : ℤ :=
  oT M (bitN j 0) 9 + oT M (bitN j 1) 8 + oT M (bitN j 2) 7 + oT M (bitN j 3) 6 + oT M (bitN j 4) 5 +
  oT M (bitN j 5) 4 + oT M (bitN j 6) 3 + oT M (bitN j 7) 2 + oT M (bitN j 8) 1 + oT M (bitN j 9) 0

/-- low part of the outer rows: bits `i = 0..5` of `d`, divisors `2^(15-i)` -/
def outerLo (M : ℤ) (d : ℕ) : ℤ :=
  oT M (bitN d 0) 15 + oT M (bitN d 1) 14 + oT M (bitN d 2) 13 + oT M (bitN d 3) 12 + oT M (bitN d 4) 11 +
  oT M (bitN d 5) 10

theorem outerRows_split (M : ℤ) (j d : ℕ) (hd : d < 64) :
    outerRows M (64 * j + d) = outerLo M d + outerHi M j := by
  simp only [outerRows, List.range, List.range.loop, List.foldl]
  have b0 : bitN (64 * j + d) 0 = bitN d 0 := by simp only [bitN]; omega
  have b1 : bitN (64 * j + d) 1 = bitN d 1 := by simp only [bitN]; omega
  have b2 : bitN (64 * j + d) 2 = bitN d 2 := by simp only [bitN]; omega
  have b3 : bitN (64 * j + d) 3 = bitN d 3 := by simp only [bitN]; omega
  have b4 : bitN (64 * j + d) 4 = bitN d 4 := by simp only [bitN]; omega
  have b5 : bitN (64 * j + d) 5 = bitN d 5 := by simp only [bitN]; omega
  have b6 : bitN (64 * j + d) 6 = bitN j 0 := by simp only [bitN]; omega
  have b7 : bitN (64 * j + d) 7 = bitN j 1 := by simp only [bitN]; omega
  have b8 : bitN (64 * j + d) 8 = bitN j 2 := by simp only [bitN]; omega
  have b9 : bitN (64 * j + d) 9 = bitN j 3 := by simp only [bitN]; omega
  have b10 : bitN (64 * j + d) 10 = bitN j 4 := by simp only [bitN]; omega
  have b11 : bitN (64 * j + d) 11 = bitN j 5 := by simp only [bitN]; omega
  have b12 : bitN (64 * j + d) 12 = bitN j 6 := by simp only [bitN]; omega
  have b13 : bitN (64 * j + d) 13 = bitN j 7 := by simp only [bitN]; omega
  have b14 : bitN (64 * j + d) 14 = bitN j 8 := by simp only [bitN]; omega
  have b15 : bitN (64 * j + d) 15 = bitN j 9 := by simp only [bitN]; omega
  rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
  simp only [outerLo, outerHi, oT]
  norm_num
  ring

/-- the fixed low bit sum (quotients −1 for divisors 2^11..2^15, −2 for 2^10) -/
def lowL (d : ℕ) : ℤ :=
  (if bitN d 0 = 1 then -1 else 0) + (if bitN d 1 = 1 then -1 else 0) + (if bitN d 2 = 1 then -1 else 0) +
  (if bitN d 3 = 1 then -1 else 0) + (if bitN d 4 = 1 then -1 else 0) + (if bitN d 5 = 1 then -2 else 1)

theorem fdiv_pow (M : ℤ) (k : ℕ) : Int.fdiv M (2 ^ k) = M / 2 ^ k :=
  Int.fdiv_eq_ediv_of_nonneg M (by positivity)

theorem outerLo_eq (M : ℤ) (h1 : -2048 ≤ M) (h2 : M ≤ -1025) (d : ℕ) : outerLo M d = lowL d := by
  simp only [outerLo, lowL, oT, fdiv_pow]
  have q15 : M / 2 ^ 15 = -1 := by norm_num; omega
  have q14 : M / 2 ^ 14 = -1 := by norm_num; omega
  have q13 : M / 2 ^ 13 = -1 := by norm_num; omega
  have q12 : M / 2 ^ 12 = -1 := by norm_num; omega
  have q11 : M / 2 ^ 11 = -1 := by norm_num; omega
  have q10 : M / 2 ^ 10 = -2 := by norm_num; omega
  rw [q15, q14, q13, q12, q11, q10]
  norm_num

theorem ite_bit (b : ℕ) (hb : b ≤ 1) (x y : ℤ) : (if b = 1 then x else y) = y + (x - y) * (b : ℤ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> subst h <;> simp

theorem bitN_le (d i : ℕ) : bitN d i ≤ 1 := by unfold bitN; omega

/-- symbolic bound of the low bit sum against the line `−23 d / 256` -/
theorem lowL_bounds (d : ℕ) (hd : d < 64) : -455 ≤ 256 * lowL d + 23 * (d : ℤ) ∧ 256 * lowL d + 23 * (d : ℤ) ≤ 368 := by
  have hdec : d = bitN d 0 + 2 * bitN d 1 + 4 * bitN d 2 + 8 * bitN d 3 + 16 * bitN d 4 + 32 * bitN d 5 := by
    simp only [bitN]; omega
  have h0 := bitN_le d 0
  have h1 := bitN_le d 1
  have h2 := bitN_le d 2
  have h3 := bitN_le d 3
  have h4 := bitN_le d 4
  have h5 := bitN_le d 5
  simp only [lowL, ite_bit _ (bitN_le _ _)]
  generalize bitN d 0 = b0 at *
  generalize bitN d 1 = b1 at *
  generalize bitN d 2 = b2 at *
  generalize bitN d 3 = b3 at *
  generalize bitN d 4 = b4 at *
  generalize bitN d 5 = b5 at *
  subst hdec
  push_cast
  omega

/-- the high-part value of block `j` (computable): `H j = C0full + outerHi (M j) j` -/
def Mb (j : ℕ) : ℤ := -(1470 : ℤ) + sdRows 56 j
def Hb (j : ℕ) : ℤ := 26388 + outerHi (Mb j) j

/-- cell 334 output on `U = 7471104 + 64 j + d` (symbolic in `d`, and in `j` given the M range) -/
theorem gOut_block (j d : ℕ) (hj : j < 1024) (hd : d < 64) (hM1 : -2048 ≤ Mb j) (hM2 : Mb j ≤ -1025) :
    gOut (7471104 + 64 * j + d) = Int.fdiv (Hb j + lowL d) 16 := by
  rw [gOut_334 _ (by omega) (by omega)]
  unfold gOut334
  rw [zWin1_eq]
  have hz : (7471104 + 64 * j + d) % 65536 = 64 * j + d := by omega
  have hzi : (64 * j + d) / 2 ^ 6 = j := by norm_num; omega
  simp only [hz, hzi]
  rw [outerRows_split _ _ _ hd, show -(1470 : ℤ) + sdRows 56 j = Mb j from rfl, outerLo_eq _ hM1 hM2]
  unfold Hb Mb
  congr 1
  ring

end LP2Spec.M40.C
