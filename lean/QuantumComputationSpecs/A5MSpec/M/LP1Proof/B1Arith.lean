/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step (b) for B1 — arithmetic of carry chains over GF(2). `chain_sum`: a ripple carry chain `c_{j+1}
= c_j + (x_j+c_j)(y_j+c_j)` (= maj) adds. `comparator`: the chain on the sum bits and the
complemented `y` with carry-in `¬c_0` ends with `¬c_m` (it erases the carry-out).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Run

@[expose] public section

namespace LP1Proof.B1

theorem bit_step : ∀ x y c : ZMod 2,
    (x + y + c).val + 2 * (c + (x + c) * (y + c)).val = x.val + y.val + c.val := by decide

theorem val_le_one : ∀ x : ZMod 2, x.val ≤ 1 := by decide

theorem val_add_one_add : ∀ x : ZMod 2, (x + 1).val + x.val = 1 := by decide

theorem eq_add_one_of_val : ∀ a b : ZMod 2, a.val + b.val = 1 → a = b + 1 := by decide

theorem chain_sum (x y c : ℕ → ZMod 2) : ∀ m : ℕ,
    (∀ j < m, c (j + 1) = c j + (x j + c j) * (y j + c j)) →
    (∑ j ∈ Finset.range m, (x j + y j + c j).val * 2 ^ j) + (c m).val * 2 ^ m =
      (∑ j ∈ Finset.range m, (x j).val * 2 ^ j) + (∑ j ∈ Finset.range m, (y j).val * 2 ^ j) +
        (c 0).val
  | 0, _ => by simp
  | m + 1, h => by
      have ih := chain_sum x y c m (fun j hj ↦ h j (by omega))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, h m (by omega)]
      have hb := bit_step (x m) (y m) (c m)
      have hb' : ((x m + y m + c m).val + 2 * (c m + (x m + c m) * (y m + c m)).val) * 2 ^ m =
          ((x m).val + (y m).val + (c m).val) * 2 ^ m := by rw [hb]
      rw [pow_succ]
      nlinarith [ih, hb']

theorem sum_bits_lt (b : ℕ → ZMod 2) : ∀ m : ℕ,
    (∑ j ∈ Finset.range m, (b j).val * 2 ^ j) < 2 ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := sum_bits_lt b m
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := val_le_one (b m)
      have h2 : (b m).val * 2 ^ m ≤ 2 ^ m :=
        (Nat.mul_le_mul_right _ h1).trans_eq (one_mul _)
      omega

theorem sum_compl (y : ℕ → ZMod 2) : ∀ m : ℕ,
    (∑ j ∈ Finset.range m, (y j + 1).val * 2 ^ j) + (∑ j ∈ Finset.range m, (y j).val * 2 ^ j) + 1
      = 2 ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := sum_compl y m
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      have h1 := val_add_one_add (y m)
      have h2 : ((y m + 1).val + (y m).val) * 2 ^ m = 2 ^ m := by rw [h1, one_mul]
      nlinarith [ih, h2]

theorem comparator (x y c d : ℕ → ZMod 2) (m : ℕ)
    (hc : ∀ j < m, c (j + 1) = c j + (x j + c j) * (y j + c j))
    (hd : ∀ j < m, d (j + 1) = d j + ((x j + y j + c j) + d j) * ((y j + 1) + d j))
    (h0 : d 0 = c 0 + 1) : d m = c m + 1 := by
  have e1 := chain_sum x y c m hc
  have e2 := chain_sum (fun j ↦ x j + y j + c j) (fun j ↦ y j + 1) d m hd
  have e3 := sum_compl y m
  have b1 := sum_bits_lt (fun j ↦ (x j + y j + c j) + (y j + 1) + d j) m
  have b2 := sum_bits_lt x m
  have h00 : (d 0).val + (c 0).val = 1 := by rw [h0]; exact val_add_one_add _
  apply eq_add_one_of_val
  try simp only at e2 b1
  have hc1 := val_le_one (c m)
  have hd1 := val_le_one (d m)
  generalize (∑ j ∈ Finset.range m, (x j + y j + c j + (y j + 1) + d j).val * 2 ^ j) = S' at e2 b1
  generalize (∑ j ∈ Finset.range m, (x j + y j + c j).val * 2 ^ j) = S at e1 e2
  generalize (∑ j ∈ Finset.range m, (y j + 1).val * 2 ^ j) = Y' at e2 e3
  generalize (∑ j ∈ Finset.range m, (y j).val * 2 ^ j) = Y at e1 e3
  generalize (∑ j ∈ Finset.range m, (x j).val * 2 ^ j) = X at e1 b2
  generalize 2 ^ m = P at e1 e2 e3 b1 b2
  interval_cases hcm : (c m).val <;> interval_cases hdm : (d m).val <;> omega

end LP1Proof.B1
