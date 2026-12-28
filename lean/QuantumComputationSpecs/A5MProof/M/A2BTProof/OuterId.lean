/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The arithmetic identity of the outer Horner rows, in bit variables.

`outer_rows_id`: for bits `z0 … z15` (the window `z`) and `a0 … a16` (the accumulator, bit 0 first),
with `A = Σ a_k 2^k - 2^17`, `Σ_j C_j + constK = outerRows A z + 2^29`, where the row sum `C_j` is
the sum of the XNOR bits `¬(z_j ⊕ a_k)` (`k = 15 - j … 16`) at weights `2^(k - (15 - j))` plus
`¬z_j` at weight `2^(j + 2)`. These are the 168 forms of the `LP1FSpec.Outer.cols`, grouped by row
instead of by column, under the wire reading (z bit j = wire j + 1; a bit k = wire 93, 81, 92, 91,
76, 90, 89, 88, 78, 80, 87, 74, 50, 73, 64, 72, 71). `colSum_rows` proves that the
`LP1FProof.D.colSum` is this row sum (wires read as above), and `addend_outerRows` puts the two
together: `addend = (outerRows (a - 2^17) z + 2^29) / 2`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Model
public import QuantumComputationSpecs.A5MProof.M.LP1FProof.Defs

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open Operator LP1Spec
open LP2Spec.M40 (outerRows bitN)

theorem xn_val : ∀ x y : ZMod 2, ((x + (y + 0) + 1 : ZMod 2).val : ℤ) =
    if x.val = 1 then (y.val : ℤ) else 1 - (y.val : ℤ) := by decide

theorem nt_val : ∀ x : ZMod 2, ((x + 0 + 1 : ZMod 2).val : ℤ) = if x.val = 1 then 0 else 1 := by
  decide

theorem outerRows_unfold (A : ℤ) (z : ℕ) : outerRows A z =
    ((((((((((((((((0 + (if bitN z 0 = 1 then Int.fdiv A 32768 else -Int.fdiv A 32768 - 1)) + (if bitN z 1 = 1 then Int.fdiv A 16384 else -Int.fdiv A 16384 - 1)) + (if bitN z 2 = 1 then Int.fdiv A 8192 else -Int.fdiv A 8192 - 1)) + (if bitN z 3 = 1 then Int.fdiv A 4096 else -Int.fdiv A 4096 - 1)) + (if bitN z 4 = 1 then Int.fdiv A 2048 else -Int.fdiv A 2048 - 1)) + (if bitN z 5 = 1 then Int.fdiv A 1024 else -Int.fdiv A 1024 - 1)) + (if bitN z 6 = 1 then Int.fdiv A 512 else -Int.fdiv A 512 - 1)) + (if bitN z 7 = 1 then Int.fdiv A 256 else -Int.fdiv A 256 - 1)) + (if bitN z 8 = 1 then Int.fdiv A 128 else -Int.fdiv A 128 - 1)) + (if bitN z 9 = 1 then Int.fdiv A 64 else -Int.fdiv A 64 - 1)) + (if bitN z 10 = 1 then Int.fdiv A 32 else -Int.fdiv A 32 - 1)) + (if bitN z 11 = 1 then Int.fdiv A 16 else -Int.fdiv A 16 - 1)) + (if bitN z 12 = 1 then Int.fdiv A 8 else -Int.fdiv A 8 - 1)) + (if bitN z 13 = 1 then Int.fdiv A 4 else -Int.fdiv A 4 - 1)) + (if bitN z 14 = 1 then Int.fdiv A 2 else -Int.fdiv A 2 - 1)) + (if bitN z 15 = 1 then Int.fdiv A 1 else -Int.fdiv A 1 - 1)) := rfl

theorem orow_0 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 32768 else -Int.fdiv A 32768 - 1) + 4 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_1 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 16384 else -Int.fdiv A 16384 - 1) + 8 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_2 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 8192 else -Int.fdiv A 8192 - 1) + 16 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_3 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 4096 else -Int.fdiv A 4096 - 1) + 32 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_4 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 2048 else -Int.fdiv A 2048 - 1) + 64 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_5 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 1024 else -Int.fdiv A 1024 - 1) + 128 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_6 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 512 else -Int.fdiv A 512 - 1) + 256 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_7 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 256 else -Int.fdiv A 256 - 1) + 512 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_8 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 128 else -Int.fdiv A 128 - 1) + 1024 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_9 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 64 else -Int.fdiv A 64 - 1) + 2048 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_10 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 32 else -Int.fdiv A 32 - 1) + 4096 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_11 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 16 else -Int.fdiv A 16 - 1) + 8192 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_12 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 8 else -Int.fdiv A 8 - 1) + 16384 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_13 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a2 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 4 else -Int.fdiv A 4 - 1) + 32768 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_14 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a1 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a2 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 65536 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 2 else -Int.fdiv A 2 - 1) + 65536 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem orow_15 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) (A : ℤ)
    (hA : A = 1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) :
    1 * ((z + (a0 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (a1 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (a2 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((z + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 65536 * ((z + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 131072 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then Int.fdiv A 1 else -Int.fdiv A 1 - 1) + 131072 := by
  have b0 := ZMod.val_lt a0
  have b1 := ZMod.val_lt a1
  have b2 := ZMod.val_lt a2
  have b3 := ZMod.val_lt a3
  have b4 := ZMod.val_lt a4
  have b5 := ZMod.val_lt a5
  have b6 := ZMod.val_lt a6
  have b7 := ZMod.val_lt a7
  have b8 := ZMod.val_lt a8
  have b9 := ZMod.val_lt a9
  have b10 := ZMod.val_lt a10
  have b11 := ZMod.val_lt a11
  have b12 := ZMod.val_lt a12
  have b13 := ZMod.val_lt a13
  have b14 := ZMod.val_lt a14
  have b15 := ZMod.val_lt a15
  have b16 := ZMod.val_lt a16
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  simp only [xn_val, nt_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

set_option maxHeartbeats 2000000 in
-- 16 row lemmas and 16 bit lemmas are combined by `linarith`
/-- **the outer rows**: row sums of XNOR bits plus the constant `constK` are `outerRows` plus `2^29` -/
theorem outer_rows_id (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ZMod 2) :
    (1 * ((z0 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z0 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z0 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z1 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z1 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z1 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z1 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z2 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z2 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z2 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z2 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z2 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z3 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z3 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z3 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z3 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z3 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z3 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z4 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z4 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z4 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z4 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z4 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z4 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z4 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z5 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z5 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z5 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z5 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z5 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z5 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z5 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z5 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z6 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z6 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z6 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z6 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z6 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z6 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z6 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z6 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z6 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z7 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z7 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z7 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z7 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z7 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z7 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z7 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z7 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z7 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z7 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z8 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z8 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z8 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z8 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z8 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z8 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z8 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z8 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z8 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z8 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z8 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z9 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z9 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z9 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z9 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z9 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z9 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z9 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z9 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z9 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z9 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z9 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z9 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z10 + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z10 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z10 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z10 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z10 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z10 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z10 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z10 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z10 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z10 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z10 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z10 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z10 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z11 + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z11 + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z11 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z11 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z11 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z11 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z11 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z11 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z11 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z11 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z11 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z11 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z11 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z11 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z12 + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z12 + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z12 + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z12 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z12 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z12 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z12 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z12 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z12 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z12 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z12 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z12 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z12 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z12 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z12 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z13 + (a2 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z13 + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z13 + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z13 + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z13 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z13 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z13 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z13 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z13 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z13 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z13 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z13 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z13 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z13 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z13 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((z13 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z14 + (a1 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z14 + (a2 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z14 + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z14 + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z14 + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z14 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z14 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z14 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z14 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z14 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z14 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z14 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z14 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z14 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z14 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((z14 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 65536 * ((z14 + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((z15 + (a0 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z15 + (a1 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z15 + (a2 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z15 + (a3 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z15 + (a4 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z15 + (a5 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z15 + (a6 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z15 + (a7 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z15 + (a8 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z15 + (a9 + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((z15 + (a10 + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((z15 + (a11 + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((z15 + (a12 + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((z15 + (a13 + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((z15 + (a14 + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((z15 + (a15 + 0) + 1 : ZMod 2).val : ℤ) + 65536 * ((z15 + (a16 + 0) + 1 : ZMod 2).val : ℤ) + 131072 * ((z15 + 0 + 1 : ZMod 2).val : ℤ)) +
    (LP1FSpec.Outer.constK : ℤ) =
      outerRows (1 * (a0.val : ℤ) + 2 * (a1.val : ℤ) + 4 * (a2.val : ℤ) + 8 * (a3.val : ℤ) + 16 * (a4.val : ℤ) + 32 * (a5.val : ℤ) + 64 * (a6.val : ℤ) + 128 * (a7.val : ℤ) + 256 * (a8.val : ℤ) + 512 * (a9.val : ℤ) + 1024 * (a10.val : ℤ) + 2048 * (a11.val : ℤ) + 4096 * (a12.val : ℤ) + 8192 * (a13.val : ℤ) + 16384 * (a14.val : ℤ) + 32768 * (a15.val : ℤ) + 65536 * (a16.val : ℤ) - 131072) (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) + 536870912 := by
  have c0 := ZMod.val_lt z0
  have c1 := ZMod.val_lt z1
  have c2 := ZMod.val_lt z2
  have c3 := ZMod.val_lt z3
  have c4 := ZMod.val_lt z4
  have c5 := ZMod.val_lt z5
  have c6 := ZMod.val_lt z6
  have c7 := ZMod.val_lt z7
  have c8 := ZMod.val_lt z8
  have c9 := ZMod.val_lt z9
  have c10 := ZMod.val_lt z10
  have c11 := ZMod.val_lt z11
  have c12 := ZMod.val_lt z12
  have c13 := ZMod.val_lt z13
  have c14 := ZMod.val_lt z14
  have c15 := ZMod.val_lt z15
  have hb0 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 0 = z0.val := by
    unfold bitN
    omega
  have hb1 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 1 = z1.val := by
    unfold bitN
    omega
  have hb2 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 2 = z2.val := by
    unfold bitN
    omega
  have hb3 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 3 = z3.val := by
    unfold bitN
    omega
  have hb4 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 4 = z4.val := by
    unfold bitN
    omega
  have hb5 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 5 = z5.val := by
    unfold bitN
    omega
  have hb6 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 6 = z6.val := by
    unfold bitN
    omega
  have hb7 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 7 = z7.val := by
    unfold bitN
    omega
  have hb8 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 8 = z8.val := by
    unfold bitN
    omega
  have hb9 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 9 = z9.val := by
    unfold bitN
    omega
  have hb10 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 10 = z10.val := by
    unfold bitN
    omega
  have hb11 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 11 = z11.val := by
    unfold bitN
    omega
  have hb12 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 12 = z12.val := by
    unfold bitN
    omega
  have hb13 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 13 = z13.val := by
    unfold bitN
    omega
  have hb14 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 14 = z14.val := by
    unfold bitN
    omega
  have hb15 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512 + z10.val * 1024 + z11.val * 2048 + z12.val * 4096 + z13.val * 8192 + z14.val * 16384 + z15.val * 32768) 15 = z15.val := by
    unfold bitN
    omega
  have r0 := orow_0 z0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r1 := orow_1 z1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r2 := orow_2 z2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r3 := orow_3 z3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r4 := orow_4 z4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r5 := orow_5 z5 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r6 := orow_6 z6 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r7 := orow_7 z7 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r8 := orow_8 z8 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r9 := orow_9 z9 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r10 := orow_10 z10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r11 := orow_11 z11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r12 := orow_12 z12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r13 := orow_13 z13 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r14 := orow_14 z14 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have r15 := orow_15 z15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 _ rfl
  have hK : (LP1FSpec.Outer.constK : ℤ) = 536608772 := by
    unfold LP1FSpec.Outer.constK
    norm_num
  rw [outerRows_unfold]
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15]
  linarith [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]


/-- the window `z` on wires 1–16 (bit `j` on wire `j + 1`) -/
def zWire (β : BitAssignment 108) : ℕ :=
  (β (LP1ESpec.wq 1)).val * 1 + (β (LP1ESpec.wq 2)).val * 2 + (β (LP1ESpec.wq 3)).val * 4 + (β (LP1ESpec.wq 4)).val * 8 + (β (LP1ESpec.wq 5)).val * 16 + (β (LP1ESpec.wq 6)).val * 32 + (β (LP1ESpec.wq 7)).val * 64 + (β (LP1ESpec.wq 8)).val * 128 + (β (LP1ESpec.wq 9)).val * 256 + (β (LP1ESpec.wq 10)).val * 512 + (β (LP1ESpec.wq 11)).val * 1024 + (β (LP1ESpec.wq 12)).val * 2048 + (β (LP1ESpec.wq 13)).val * 4096 + (β (LP1ESpec.wq 14)).val * 8192 + (β (LP1ESpec.wq 15)).val * 16384 + (β (LP1ESpec.wq 16)).val * 32768

/-- the accumulator on its 17 wires (bit 0 on wire 93, …, bit 16 on wire 71), minus `2^17` -/
def aWire (β : BitAssignment 108) : ℤ :=
  1 * ((β (LP1ESpec.wq 93)).val : ℤ) + 2 * ((β (LP1ESpec.wq 81)).val : ℤ) + 4 * ((β (LP1ESpec.wq 92)).val : ℤ) + 8 * ((β (LP1ESpec.wq 91)).val : ℤ) + 16 * ((β (LP1ESpec.wq 76)).val : ℤ) + 32 * ((β (LP1ESpec.wq 90)).val : ℤ) + 64 * ((β (LP1ESpec.wq 89)).val : ℤ) + 128 * ((β (LP1ESpec.wq 88)).val : ℤ) + 256 * ((β (LP1ESpec.wq 78)).val : ℤ) + 512 * ((β (LP1ESpec.wq 80)).val : ℤ) + 1024 * ((β (LP1ESpec.wq 87)).val : ℤ) + 2048 * ((β (LP1ESpec.wq 74)).val : ℤ) + 4096 * ((β (LP1ESpec.wq 50)).val : ℤ) + 8192 * ((β (LP1ESpec.wq 73)).val : ℤ) + 16384 * ((β (LP1ESpec.wq 64)).val : ℤ) + 32768 * ((β (LP1ESpec.wq 72)).val : ℤ) + 65536 * ((β (LP1ESpec.wq 71)).val : ℤ) - 131072

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- 168 forms are unfolded and regrouped by row
/-- **the `colSum` is the row sum**: the 168 forms of `cols`, grouped by row -/
theorem colSum_rows (β : BitAssignment 108) :
    (LP1FProof.D.colSum β : ℤ) =
    (1 * ((β (LP1ESpec.wq 1) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 1) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 1) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 2) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 2) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 2) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 2) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 3) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 3) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 3) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 3) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 3) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 4) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 4) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 4) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 4) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 4) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 4) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 5) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 5) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 5) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 5) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 5) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 5) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 5) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 6) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 6) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 7) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 7) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 8) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 8) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 9) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 9) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 10) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 10) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 90) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 11) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((β (LP1ESpec.wq 11) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 76) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 90) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((β (LP1ESpec.wq 12) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((β (LP1ESpec.wq 12) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 91) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 76) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 90) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((β (LP1ESpec.wq 13) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((β (LP1ESpec.wq 13) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 92) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 91) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 76) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 90) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((β (LP1ESpec.wq 14) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((β (LP1ESpec.wq 14) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 81) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 92) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 91) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 76) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 90) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((β (LP1ESpec.wq 15) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 65536 * ((β (LP1ESpec.wq 15) + 0 + 1 : ZMod 2).val : ℤ)) +
    (1 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 93) + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 81) + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 92) + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 91) + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 76) + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 90) + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 89) + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 88) + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 78) + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 80) + 0) + 1 : ZMod 2).val : ℤ) + 1024 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 87) + 0) + 1 : ZMod 2).val : ℤ) + 2048 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 74) + 0) + 1 : ZMod 2).val : ℤ) + 4096 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 50) + 0) + 1 : ZMod 2).val : ℤ) + 8192 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 73) + 0) + 1 : ZMod 2).val : ℤ) + 16384 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 64) + 0) + 1 : ZMod 2).val : ℤ) + 32768 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 72) + 0) + 1 : ZMod 2).val : ℤ) + 65536 * ((β (LP1ESpec.wq 16) + (β (LP1ESpec.wq 71) + 0) + 1 : ZMod 2).val : ℤ) + 131072 * ((β (LP1ESpec.wq 16) + 0 + 1 : ZMod 2).val : ℤ)) := by
  unfold LP1FProof.D.colSum
  simp only [LP1FSpec.Outer.cols, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LP1ESpec.formBit, ↓reduceIte]
  push_cast
  ring

set_option maxRecDepth 100000 in
/-- **the outer addend in terms of the model's `outerRows`**:
`colSum + constK = outerRows (a - 2^17) z + 2^29` and `addend = (outerRows (a - 2^17) z + 2^29) / 2`,
with `z`, `a` read on the wires -/
theorem addend_outerRows (β : BitAssignment 108) :
    (LP1FProof.D.colSum β : ℤ) + (LP1FSpec.Outer.constK : ℤ) = outerRows (aWire β) (zWire β) + 536870912 ∧
      (LP1FProof.D.addend β : ℤ) = (outerRows (aWire β) (zWire β) + 536870912) / 2 := by
  have h : (LP1FProof.D.colSum β : ℤ) + (LP1FSpec.Outer.constK : ℤ) =
      outerRows (aWire β) (zWire β) + 536870912 := by
    rw [colSum_rows]
    exact outer_rows_id (β (LP1ESpec.wq 1)) (β (LP1ESpec.wq 2)) (β (LP1ESpec.wq 3)) (β (LP1ESpec.wq 4)) (β (LP1ESpec.wq 5)) (β (LP1ESpec.wq 6)) (β (LP1ESpec.wq 7)) (β (LP1ESpec.wq 8)) (β (LP1ESpec.wq 9)) (β (LP1ESpec.wq 10)) (β (LP1ESpec.wq 11)) (β (LP1ESpec.wq 12)) (β (LP1ESpec.wq 13)) (β (LP1ESpec.wq 14)) (β (LP1ESpec.wq 15)) (β (LP1ESpec.wq 16)) (β (LP1ESpec.wq 93)) (β (LP1ESpec.wq 81)) (β (LP1ESpec.wq 92)) (β (LP1ESpec.wq 91)) (β (LP1ESpec.wq 76)) (β (LP1ESpec.wq 90)) (β (LP1ESpec.wq 89)) (β (LP1ESpec.wq 88)) (β (LP1ESpec.wq 78)) (β (LP1ESpec.wq 80)) (β (LP1ESpec.wq 87)) (β (LP1ESpec.wq 74)) (β (LP1ESpec.wq 50)) (β (LP1ESpec.wq 73)) (β (LP1ESpec.wq 64)) (β (LP1ESpec.wq 72)) (β (LP1ESpec.wq 71))
  refine ⟨h, ?_⟩
  unfold LP1FProof.D.addend
  omega

end A2BTProof
