/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The arithmetic identity of the inner Horner passes, in bit variables.

`inner_rows_id`: for bits `z0 … z9` (`zi`, the upper ten bits of the window) and `c0 … c6` (the C2
field of the table word, `a = C2 = 8 · field`), `Σ_i C_i + ⌊G / 2⌋ = mconstNeg + sdRows a zi` with
`mconstNeg = 1023`, where `C_i` is the sum of the forms of row `i` of the three passes of the
`LP1ESpec.Horner.passes` (55 forms) and `G` the sum of its 7 guard forms. So the three `passAdd`
together add `mconstNeg + sdRows (wC2 w) zi`. Wire reading: z bit `i` = wire `7 + i`; bit `b` of the
C2 field = wire 70, 86, 85, 84, 63, 57, 69. `passAdd_sdRows` proves that the sum of the three
`LP1EProof.D.Horner.passAdd` is `mconstNeg + sdRows (c2Wire β) (ziWire β)` for every bit assignment.
The step from the `D.Horner.g` to `loReg` / `hiReg` is NOT proved here.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.OuterId
public import QuantumComputationSpecs.A5MProof.M.LP1EProof.Defs

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open Operator LP1Spec
open LP2Spec.M40 (sdRows bitN)

theorem id_val : ∀ x : ZMod 2, ((x + 0 + 0 : ZMod 2).val : ℤ) = if x.val = 1 then 1 else 0 := by
  decide

theorem xor_val : ∀ c z : ZMod 2, (c.val ^^^ z.val) ^^^ 1 = (z + (c + 0) + 1 : ZMod 2).val := by
  decide

theorem sdRows_unfold (a z : ℕ) : sdRows a z =
    ((((((((((((((((((((0 + (if bitN z 0 = 1 then ((a / 1024 : ℕ) : ℤ) else -((a / 1024 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 1 = 1 then ((a / 512 : ℕ) : ℤ) else -((a / 512 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 2 = 1 then ((a / 256 : ℕ) : ℤ) else -((a / 256 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 3 = 1 then ((a / 128 : ℕ) : ℤ) else -((a / 128 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 4 = 1 then ((a / 64 : ℕ) : ℤ) else -((a / 64 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 5 = 1 then ((a / 32 : ℕ) : ℤ) else -((a / 32 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 6 = 1 then ((a / 16 : ℕ) : ℤ) else -((a / 16 : ℕ) : ℤ) - 1)) + 0) + (if bitN z 7 = 1 then ((a / 8 : ℕ) : ℤ) else -((a / 8 : ℕ) : ℤ) - 1)) + (1 - ((bitN z 7 : ℕ) : ℤ))) + (if bitN z 8 = 1 then ((a / 4 : ℕ) : ℤ) else -((a / 4 : ℕ) : ℤ) - 1)) + (1 - ((bitN z 8 : ℕ) : ℤ))) + (if bitN z 9 = 1 then ((a / 2 : ℕ) : ℤ) else -((a / 2 : ℕ) : ℤ) - 1)) + (1 - ((bitN z 9 : ℕ) : ℤ))) +
      ((((((((((0 + ((bitN a 9 ^^^ bitN z 0) ^^^ 1)) + ((bitN a 8 ^^^ bitN z 1) ^^^ 1)) + ((bitN a 7 ^^^ bitN z 2) ^^^ 1)) + ((bitN a 6 ^^^ bitN z 3) ^^^ 1)) + ((bitN a 5 ^^^ bitN z 4) ^^^ 1)) + ((bitN a 4 ^^^ bitN z 5) ^^^ 1)) + ((bitN a 3 ^^^ bitN z 6) ^^^ 1))) / 2 : ℕ) : ℤ) := rfl

theorem irow_0 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    1 * ((z + 0 + 0 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 1024 : ℕ) : ℤ) else -((A / 1024 : ℕ) : ℤ) - 1) + 0 + 1 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_1 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    2 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 1 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 512 : ℕ) : ℤ) else -((A / 512 : ℕ) : ℤ) - 1) + 0 + 2 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_2 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    4 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 1 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 256 : ℕ) : ℤ) else -((A / 256 : ℕ) : ℤ) - 1) + 0 + 4 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_3 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    8 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 128 : ℕ) : ℤ) else -((A / 128 : ℕ) : ℤ) - 1) + 0 + 8 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_4 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    16 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 64 : ℕ) : ℤ) else -((A / 64 : ℕ) : ℤ) - 1) + 0 + 16 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_5 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    16 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (c3 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 32 : ℕ) : ℤ) else -((A / 32 : ℕ) : ℤ) - 1) + 0 + 32 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_6 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    16 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z + (c1 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + (c2 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 16 : ℕ) : ℤ) else -((A / 16 : ℕ) : ℤ) - 1) + 0 + 64 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_7 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    32 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z + (c0 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z + 0 + 1 : ZMod 2).val : ℤ) + 2 * ((z + (c1 + 0) + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 8 : ℕ) : ℤ) else -((A / 8 : ℕ) : ℤ) - 1) + (1 - ((z.val : ℕ) : ℤ)) + 128 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_8 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    32 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + (c1 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + 0 + 0 : ZMod 2).val : ℤ) + 2 * ((z + (c0 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z + 0 + 1 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 4 : ℕ) : ℤ) else -((A / 4 : ℕ) : ℤ) - 1) + (1 - ((z.val : ℕ) : ℤ)) + 256 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

theorem irow_9 (z c0 c1 c2 c3 c4 c5 c6 : ZMod 2) (A : ℕ)
    (hA : A = c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) :
    4 * ((z + (c0 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z + 0 + 1 : ZMod 2).val : ℤ) + 16 * ((z + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z + (c1 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z + 0 + 0 : ZMod 2).val : ℤ) =
      (if z.val = 1 then ((A / 2 : ℕ) : ℤ) else -((A / 2 : ℕ) : ℤ) - 1) + (1 - ((z.val : ℕ) : ℤ)) + 512 := by
  have bz := ZMod.val_lt z
  have b0 := ZMod.val_lt c0
  have b1 := ZMod.val_lt c1
  have b2 := ZMod.val_lt c2
  have b3 := ZMod.val_lt c3
  have b4 := ZMod.val_lt c4
  have b5 := ZMod.val_lt c5
  have b6 := ZMod.val_lt c6
  simp only [xn_val, nt_val, id_val]
  subst hA
  by_cases hz : z.val = 1
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    omega

set_option maxHeartbeats 2000000 in
-- 10 row lemmas and 17 bit lemmas are combined by `linarith`
/-- **the inner passes**: the row sums plus half the guard sum are `mconstNeg + sdRows` -/
theorem inner_rows_id (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 c2 c3 c4 c5 c6 : ZMod 2) :
    (1 * ((z0 + 0 + 0 : ZMod 2).val : ℤ)) +
    (2 * ((z1 + 0 + 0 : ZMod 2).val : ℤ) + 1 * ((z1 + (c6 + 0) + 1 : ZMod 2).val : ℤ)) +
    (4 * ((z2 + 0 + 0 : ZMod 2).val : ℤ) + 1 * ((z2 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z2 + (c6 + 0) + 1 : ZMod 2).val : ℤ)) +
    (8 * ((z3 + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z3 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z3 + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z3 + (c5 + 0) + 1 : ZMod 2).val : ℤ)) +
    (16 * ((z4 + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z4 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z4 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z4 + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z4 + (c4 + 0) + 1 : ZMod 2).val : ℤ)) +
    (16 * ((z5 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z5 + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z5 + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z5 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z5 + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z5 + (c3 + 0) + 1 : ZMod 2).val : ℤ)) +
    (16 * ((z6 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z6 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z6 + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z6 + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z6 + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z6 + (c1 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z6 + (c2 + 0) + 1 : ZMod 2).val : ℤ)) +
    (32 * ((z7 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z7 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z7 + 0 + 0 : ZMod 2).val : ℤ) + 4 * ((z7 + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z7 + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z7 + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z7 + (c0 + 0) + 1 : ZMod 2).val : ℤ) + 1 * ((z7 + 0 + 1 : ZMod 2).val : ℤ) + 2 * ((z7 + (c1 + 0) + 1 : ZMod 2).val : ℤ)) +
    (32 * ((z8 + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z8 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z8 + (c1 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z8 + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 16 * ((z8 + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z8 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z8 + 0 + 0 : ZMod 2).val : ℤ) + 2 * ((z8 + (c0 + 0) + 1 : ZMod 2).val : ℤ) + 2 * ((z8 + 0 + 1 : ZMod 2).val : ℤ)) +
    (4 * ((z9 + (c0 + 0) + 1 : ZMod 2).val : ℤ) + 4 * ((z9 + 0 + 1 : ZMod 2).val : ℤ) + 16 * ((z9 + (c2 + 0) + 1 : ZMod 2).val : ℤ) + 8 * ((z9 + (c1 + 0) + 1 : ZMod 2).val : ℤ) + 32 * ((z9 + (c3 + 0) + 1 : ZMod 2).val : ℤ) + 64 * ((z9 + (c4 + 0) + 1 : ZMod 2).val : ℤ) + 128 * ((z9 + (c5 + 0) + 1 : ZMod 2).val : ℤ) + 256 * ((z9 + (c6 + 0) + 1 : ZMod 2).val : ℤ) + 512 * ((z9 + 0 + 0 : ZMod 2).val : ℤ)) +
    ((((((((((0 + (z0 + (c6 + 0) + 1 : ZMod 2).val) + (z1 + (c5 + 0) + 1 : ZMod 2).val) + (z2 + (c4 + 0) + 1 : ZMod 2).val) + (z3 + (c3 + 0) + 1 : ZMod 2).val) + (z4 + (c2 + 0) + 1 : ZMod 2).val) + (z5 + (c1 + 0) + 1 : ZMod 2).val) + (z6 + (c0 + 0) + 1 : ZMod 2).val)) / 2 : ℕ) : ℤ) =
      1023 + sdRows (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) := by
  have d0 := ZMod.val_lt z0
  have d1 := ZMod.val_lt z1
  have d2 := ZMod.val_lt z2
  have d3 := ZMod.val_lt z3
  have d4 := ZMod.val_lt z4
  have d5 := ZMod.val_lt z5
  have d6 := ZMod.val_lt z6
  have d7 := ZMod.val_lt z7
  have d8 := ZMod.val_lt z8
  have d9 := ZMod.val_lt z9
  have e0 := ZMod.val_lt c0
  have e1 := ZMod.val_lt c1
  have e2 := ZMod.val_lt c2
  have e3 := ZMod.val_lt c3
  have e4 := ZMod.val_lt c4
  have e5 := ZMod.val_lt c5
  have e6 := ZMod.val_lt c6
  have hz0 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 0 = z0.val := by
    unfold bitN
    omega
  have hz1 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 1 = z1.val := by
    unfold bitN
    omega
  have hz2 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 2 = z2.val := by
    unfold bitN
    omega
  have hz3 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 3 = z3.val := by
    unfold bitN
    omega
  have hz4 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 4 = z4.val := by
    unfold bitN
    omega
  have hz5 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 5 = z5.val := by
    unfold bitN
    omega
  have hz6 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 6 = z6.val := by
    unfold bitN
    omega
  have hz7 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 7 = z7.val := by
    unfold bitN
    omega
  have hz8 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 8 = z8.val := by
    unfold bitN
    omega
  have hz9 : bitN (z0.val * 1 + z1.val * 2 + z2.val * 4 + z3.val * 8 + z4.val * 16 + z5.val * 32 + z6.val * 64 + z7.val * 128 + z8.val * 256 + z9.val * 512) 9 = z9.val := by
    unfold bitN
    omega
  have ha0 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 9 = c6.val := by
    unfold bitN
    omega
  have ha1 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 8 = c5.val := by
    unfold bitN
    omega
  have ha2 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 7 = c4.val := by
    unfold bitN
    omega
  have ha3 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 6 = c3.val := by
    unfold bitN
    omega
  have ha4 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 5 = c2.val := by
    unfold bitN
    omega
  have ha5 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 4 = c1.val := by
    unfold bitN
    omega
  have ha6 : bitN (c0.val * 8 + c1.val * 16 + c2.val * 32 + c3.val * 64 + c4.val * 128 + c5.val * 256 + c6.val * 512) 3 = c0.val := by
    unfold bitN
    omega
  have r0 := irow_0 z0 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r1 := irow_1 z1 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r2 := irow_2 z2 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r3 := irow_3 z3 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r4 := irow_4 z4 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r5 := irow_5 z5 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r6 := irow_6 z6 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r7 := irow_7 z7 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r8 := irow_8 z8 c0 c1 c2 c3 c4 c5 c6 _ rfl
  have r9 := irow_9 z9 c0 c1 c2 c3 c4 c5 c6 _ rfl
  rw [sdRows_unfold]
  simp only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, ha0, ha1, ha2, ha3, ha4, ha5, ha6, xor_val]
  linarith [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]

/-- `zi` (the upper ten bits of the window) on wires 7–16 -/
def ziWire (β : BitAssignment 108) : ℕ :=
  (β (LP1EProof.D.wq 7)).val * 1 + (β (LP1EProof.D.wq 8)).val * 2 + (β (LP1EProof.D.wq 9)).val * 4 + (β (LP1EProof.D.wq 10)).val * 8 + (β (LP1EProof.D.wq 11)).val * 16 + (β (LP1EProof.D.wq 12)).val * 32 + (β (LP1EProof.D.wq 13)).val * 64 + (β (LP1EProof.D.wq 14)).val * 128 + (β (LP1EProof.D.wq 15)).val * 256 + (β (LP1EProof.D.wq 16)).val * 512

/-- `C2 = 8 · field` on the seven C2 wires (bit `b` of the field on wire 70, 86, 85, 84, 63, 57, 69) -/
def c2Wire (β : BitAssignment 108) : ℕ :=
  (β (LP1EProof.D.wq 70)).val * 8 + (β (LP1EProof.D.wq 86)).val * 16 + (β (LP1EProof.D.wq 85)).val * 32 + (β (LP1EProof.D.wq 84)).val * 64 + (β (LP1EProof.D.wq 63)).val * 128 + (β (LP1EProof.D.wq 57)).val * 256 + (β (LP1EProof.D.wq 69)).val * 512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- the 62 forms of the three passes are unfolded and regrouped by row
/-- **the three `passAdd` together add `mconstNeg + sdRows C2 zi`** (all bit assignments),
with `C2`, `zi` read on the wires -/
theorem passAdd_sdRows (β : BitAssignment 108) :
    (((LP1ESpec.Horner.passes.map (LP1EProof.D.Horner.passAdd β)).sum : ℕ) : ℤ) =
      1023 + sdRows (c2Wire β) (ziWire β) := by
  have h := inner_rows_id (β (LP1EProof.D.wq 7)) (β (LP1EProof.D.wq 8)) (β (LP1EProof.D.wq 9)) (β (LP1EProof.D.wq 10)) (β (LP1EProof.D.wq 11)) (β (LP1EProof.D.wq 12)) (β (LP1EProof.D.wq 13)) (β (LP1EProof.D.wq 14)) (β (LP1EProof.D.wq 15)) (β (LP1EProof.D.wq 16)) (β (LP1EProof.D.wq 70)) (β (LP1EProof.D.wq 86)) (β (LP1EProof.D.wq 85)) (β (LP1EProof.D.wq 84)) (β (LP1EProof.D.wq 63)) (β (LP1EProof.D.wq 57)) (β (LP1EProof.D.wq 69))
  unfold c2Wire ziWire
  rw [← h]
  simp only [LP1ESpec.Horner.passes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LP1EProof.D.Horner.passAdd, LP1EProof.D.formBit, ↓reduceIte]
  push_cast
  omega

end A2BTProof
