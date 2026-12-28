/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step (b) for B1 — the data function: `runL ps = g` on valid inputs.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Final

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof.B1

open LP1Spec LP1Proof

theorem xv_eq (β : BitAssignment 108) (j : ℕ) (hj : j < 25) :
    xv β j = β sW + β (bW ⟨j, hj⟩) := by
  have h1 : av T β 24 = β sW := av_inp β sW
  have h2 : av T β (25 + j) = β (bW ⟨j, hj⟩) := av_inp β (bW ⟨j, hj⟩)
  simp only [xv, fev_cons, fev_nil, add_zero, h1, h2]

theorem xor_eq (β : BitAssignment 108) :
    regV bW β ^^^ (β sW).val * M25 = ∑ j ∈ Finset.range 25, (xv β j).val * 2 ^ j := by
  rw [Finset.sum_range (fun j ↦ (xv β j).val * 2 ^ j)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  unfold regV
  rw [sum_testBit 25 (fun j ↦ β (bW j)) i, sum_testBit 25 (fun j : Fin 25 ↦ xv β j) i]
  have hM : ∀ i, (M25.testBit i) = decide (i < 25) := fun i ↦ by
    rw [M25, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 25
  · rw [dif_pos hi, dif_pos hi, xv_eq β i hi]
    rcases bit_cases (β sW) with hs | hs <;> rw [hs]
    · simp
    · have : (1 : ZMod 2).val = 1 := rfl
      rw [this, one_mul, hM, decide_eq_true hi]
      rcases bit_cases (β (bW ⟨i, hi⟩)) with hb | hb <;> rw [hb] <;> decide
  · rw [dif_neg hi, dif_neg hi]
    rcases bit_cases (β sW) with hs | hs <;> rw [hs]
    · simp
    · have : (1 : ZMod 2).val = 1 := rfl
      rw [this, one_mul, hM, decide_eq_false hi]; rfl

theorem yv_sum (β : BitAssignment 108) :
    regV c0W β = ∑ j ∈ Finset.range 25, (yv β j).val * 2 ^ j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h23 : yv β 23 = 0 := rfl
  have h24 : yv β 24 = 0 := rfl
  rw [h23, h24, Finset.sum_range (fun j ↦ (yv β j).val * 2 ^ j)]
  simp only [ZMod.val_zero, zero_mul, add_zero]
  unfold regV
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [yv, if_pos i.isLt, recW_c0W, fev_single]

theorem sum_shift (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range 25, f j * 2 ^ j =
      ∑ j ∈ Finset.range 18, f j * 2 ^ j + 2 ^ 18 * ∑ j ∈ Finset.range 7, f (18 + j) * 2 ^ j := by
  rw [show 25 = 18 + 7 from rfl, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]; ring

theorem sum_vb (β : BitAssignment 108) :
    ∑ j ∈ Finset.range 25, (vb β j).val * 2 ^ j = bNew β := by
  have e1 := chain_sum (xv β) (yv β) (cL β) 18 (chainL β)
  have e2 := chain_sum (fun j ↦ xv β (18 + j)) (fun j ↦ yv β (18 + j)) (ch β) 7 (chainH β)
  have e3 := chain_sum (zv β) (fun _ ↦ 0) (ee β) 7 (fun j _ ↦ inc_id (zv β j) (ee β j))
  have b1 := sum_bits_lt (fun j ↦ xv β j + yv β j + cL β j) 18
  have b2 := sum_bits_lt (fun j ↦ zv β j + 0 + ee β j) 7
  have hc0 : (cL β 0).val = 0 := rfl
  have hch0 : (ch β 0).val = 0 := rfl
  have hee0 : ee β 0 = cL β 18 := rfl
  have hlo : ∑ j ∈ Finset.range 18, (vb β j).val * 2 ^ j =
      ∑ j ∈ Finset.range 18, (xv β j + yv β j + cL β j).val * 2 ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [vb, if_pos (Finset.mem_range.mp hj)]
  have hhi : ∑ j ∈ Finset.range 7, (vb β (18 + j)).val * 2 ^ j =
      ∑ j ∈ Finset.range 7, (zv β j + 0 + ee β j).val * 2 ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [vb, if_neg (by omega), Nat.add_sub_cancel_left, add_zero]
  have hz : ∑ j ∈ Finset.range 7, (zv β j).val * 2 ^ j =
      ∑ j ∈ Finset.range 7, (xv β (18 + j) + yv β (18 + j) + ch β j).val * 2 ^ j := rfl
  rw [sum_shift, hlo, hhi]
  unfold bNew
  rw [xor_eq, yv_sum, sum_shift (fun j ↦ (xv β j).val), sum_shift (fun j ↦ (yv β j).val)]
  try simp only at e1 e2 e3 b1 b2 ⊢
  rw [hc0] at e1
  rw [hch0, ← hz] at e2
  rw [hee0] at e3
  simp only [ZMod.val_zero, zero_mul, Finset.sum_const_zero, add_zero] at e1 e2 e3 b1 b2 ⊢
  generalize ∑ j ∈ Finset.range 18, (xv β j + yv β j + cL β j).val * 2 ^ j = L at e1 b1 ⊢
  generalize ∑ j ∈ Finset.range 7, (zv β j + ee β j).val * 2 ^ j = H at e3 b2 ⊢
  generalize ∑ j ∈ Finset.range 7, (zv β j).val * 2 ^ j = Z at e2 e3
  generalize ∑ j ∈ Finset.range 18, (xv β j).val * 2 ^ j = Xl at e1 ⊢
  generalize ∑ j ∈ Finset.range 18, (yv β j).val * 2 ^ j = Yl at e1 ⊢
  generalize ∑ j ∈ Finset.range 7, (xv β (18 + j)).val * 2 ^ j = Xh at e2 ⊢
  generalize ∑ j ∈ Finset.range 7, (yv β (18 + j)).val * 2 ^ j = Yh at e2 ⊢
  generalize (cL β 18).val = c18 at e1 e3
  generalize (ch β 7).val = c7 at e2
  generalize (ee β 7).val = e7 at e3
  norm_num at e1 e2 e3 b1 b2 ⊢
  omega

theorem bNew_testBit (β : BitAssignment 108) (i : ℕ) (hi : i < 25) :
    (bNew β).testBit i = decide (vb β i = 1) := by
  rw [← sum_vb, Finset.sum_range (fun j ↦ (vb β j).val * 2 ^ j),
    sum_testBit 25 (fun j : Fin 25 ↦ vb β j) i, dif_pos hi]

theorem hb_b : ∀ i : Fin 25, (List.finRange 25).find? (fun j ↦ decide (bW j = bW i)) = some i := by
  decide +kernel
theorem hc0_b : ∀ i : Fin 25, (List.finRange 23).find? (fun j ↦ decide (c0W j = bW i)) = none := by
  decide +kernel
theorem hb_nb : ∀ w : Fin 108, ¬(25 ≤ w.val ∧ w.val < 50) →
    (List.finRange 25).find? (fun j ↦ decide (bW j = w)) = none := by decide +kernel
theorem hc0_some : ∀ w : Fin 108,
    ((List.finRange 23).find? (fun j ↦ decide (c0W j = w))).isSome = decide (w.val ∈ c0l) := by
  decide +kernel

theorem g_b (β : BitAssignment 108) (i : Fin 25) :
    g β (bW i) = if (bNew β).testBit i then 1 else 0 := by
  simp only [g, regW, hc0_b i, hb_b i]

theorem g_nb (β : BitAssignment 108) (w : Fin 108) (hw : ¬(25 ≤ w.val ∧ w.val < 50)) :
    g β w = if w.val ∈ c0l then 0 else β w := by
  have h1 := hb_nb w hw
  have h2 := hc0_some w
  simp only [g, regW, h1]
  rcases hc : (List.finRange 23).find? (fun j ↦ decide (c0W j = w)) with _ | i
  · rw [hc] at h2
    have : w.val ∉ c0l := by simpa using h2.symm
    simp [this]
  · rw [hc] at h2
    have : w.val ∈ c0l := by simpa using h2.symm
    simp [this]

/-- **(b)** On valid inputs the classical run of the pieces is the data function `g`. -/
theorem runL_eq_g (F : ℕ → ℕ) (β : BitAssignment 108) (hv : valid F β) : runL ps β = g β := by
  have hrel := (run_valid F β hv).2.2
  funext w
  rw [hrel w]
  by_cases hb : 25 ≤ w.val ∧ w.val < 50
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 25, bW i = w := ⟨⟨w.val - 25, by omega⟩, Fin.ext (by
      simp [bW]; omega)⟩
    rw [g_b, bNew_testBit β i i.isLt, show (bW i).val = 25 + i.val from rfl,
      fev_stF_b β i i.isLt]
    exact (ite_decide_eq _).symm
  · rw [g_nb β w hb]
    by_cases h102 : w.val = 102
    · rw [h102, q102_zero, if_pos (by decide)]
    · by_cases h107 : w.val = 107
      · rw [h107, q107_zero, if_neg (by decide)]
        have : w = scratchW 5 := Fin.ext h107
        rw [this, hv.2 5]
      · rw [stF_other w.val w.isLt hb h102 h107]
        by_cases hc : w.val ∈ c0l
        · rw [if_pos (Or.inl hc), if_pos hc]; rfl
        · rw [if_neg hc]
          by_cases hs : w.val ∈ [51, 52, 53, 101, 106, 107]
          · rw [if_pos (Or.inr hs)]
            obtain ⟨j, rfl⟩ := scratch_cases w (by simpa using hs)
            rw [hv.2 j]; rfl
          · rw [if_neg (by tauto), fev_single]

end LP1Proof.B1
