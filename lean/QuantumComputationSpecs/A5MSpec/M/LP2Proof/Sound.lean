/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Soundness of the kernel test `posCheck` (7/6-term sine bounds) and the sign symmetry of `z40`.
Helper module for `LP2Proof/Spec.lean`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Evidence.Bounds

@[expose] public section

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.Ev

namespace LP2Spec.M40.Pf

/-- alternating-series bounds for `sin` on `[0, 2]`, 6 / 7 terms. -/
theorem sin_bounds7 {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800
        + x ^ 13 / 6227020800 := by
  set f : ℕ → ℝ := fun i ↦ x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) with hf
  have hs : HasSum (fun i ↦ (-1) ^ i * f i) (Real.sin x) := by
    have := Real.hasSum_sin x
    convert this using 1
    funext i
    simp only [hf]
    ring
  have htend := hs.tendsto_sum_nat
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    have hfac : ((2 * (i + 1) + 1).factorial : ℝ) =
        ((2 * i + 1).factorial : ℝ) * ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 3)) := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    have hpos : (0 : ℝ) < ((2 * i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have ht2 : x ^ 2 ≤ (2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 3) := by nlinarith
    have hp : 0 ≤ x ^ (2 * i + 1) := pow_nonneg h0 _
    simp only [hf]
    rw [hfac, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, pow_add,
      div_le_div_iff₀ (by positivity) hpos]
    calc x ^ (2 * i + 1) * x ^ 2 * ((2 * i + 1).factorial : ℝ)
        = x ^ (2 * i + 1) * ((2 * i + 1).factorial : ℝ) * x ^ 2 := by ring
      _ ≤ x ^ (2 * i + 1) * ((2 * i + 1).factorial : ℝ) *
            ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ = x ^ (2 * i + 1) * (((2 * i + 1).factorial : ℝ) *
            ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 3))) := by ring
  have hlo := hanti.alternating_series_le_tendsto htend 3
  have hhi := hanti.tendsto_le_alternating_series htend 3
  norm_num [hf, Finset.sum_range_succ, Nat.factorial] at hlo hhi
  constructor <;> linarith

theorem lowS_sound (Y A : ℕ) (h : lowS Y A = true) (hA : 2 * A ≤ 3 * Dn) :
    (A : ℝ) / Dn ≤ Real.arcsin ((Y : ℝ) / 2 ^ 23) := by
  have hd := Dn_pos
  have hA' : (2 : ℝ) * A ≤ 3 * (Dn : ℝ) := by exact_mod_cast hA
  set d : ℝ := (Dn : ℝ) with hd_def
  set θ : ℝ := (A : ℝ) / d with hθ
  have h0 : 0 ≤ θ := by positivity
  have h32 : θ ≤ 3 / 2 := by rw [hθ, div_le_iff₀ hd]; linarith
  have hmem : θ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [pi_half_gt], by linarith [pi_half_gt]⟩
  rw [Real.le_arcsin_iff_sin_le' hmem]
  have hs := (sin_bounds7 h0 (by linarith)).2
  simp only [lowS, decide_eq_true_eq] at h
  have hR : ((2 ^ 23 * (6227020800 * A * Dn ^ 12 + 51891840 * A ^ 5 * Dn ^ 8 +
      17160 * A ^ 9 * Dn ^ 4 + A ^ 13) : ℕ) : ℝ) ≤
      ((Y * 6227020800 * Dn ^ 13 + 2 ^ 23 * (1037836800 * A ^ 3 * Dn ^ 10 +
        1235520 * A ^ 7 * Dn ^ 6 + 156 * A ^ 11 * Dn ^ 2) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hR
  rw [← hd_def] at hR
  have hid : θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 + θ ^ 9 / 362880 - θ ^ 11 / 39916800
      + θ ^ 13 / 6227020800 =
      (6227020800 * A * d ^ 12 - 1037836800 * A ^ 3 * d ^ 10 + 51891840 * A ^ 5 * d ^ 8 -
        1235520 * A ^ 7 * d ^ 6 + 17160 * A ^ 9 * d ^ 4 - 156 * A ^ 11 * d ^ 2 + A ^ 13) /
        (6227020800 * d ^ 13) := by
    rw [hθ]; field_simp; ring
  have hfin : (6227020800 * A * d ^ 12 - 1037836800 * A ^ 3 * d ^ 10 + 51891840 * A ^ 5 * d ^ 8 -
        1235520 * A ^ 7 * d ^ 6 + 17160 * A ^ 9 * d ^ 4 - 156 * A ^ 11 * d ^ 2 + A ^ 13) /
        (6227020800 * d ^ 13) ≤ (Y : ℝ) / 2 ^ 23 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hR]
  linarith

theorem upS_sound (Y A : ℕ) (h : upS Y A = true) (hA : 2 * A ≤ 3 * Dn) :
    Real.arcsin ((Y : ℝ) / 2 ^ 23) ≤ (A : ℝ) / Dn := by
  have hd := Dn_pos
  have hA' : (2 : ℝ) * A ≤ 3 * (Dn : ℝ) := by exact_mod_cast hA
  set d : ℝ := (Dn : ℝ) with hd_def
  set θ : ℝ := (A : ℝ) / d with hθ
  have h0 : 0 ≤ θ := by positivity
  have h32 : θ ≤ 3 / 2 := by rw [hθ, div_le_iff₀ hd]; linarith
  have hmem : θ ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [pi_half_gt], by linarith [pi_half_gt]⟩
  rw [Real.arcsin_le_iff_le_sin' hmem]
  have hs := (sin_bounds7 h0 (by linarith)).1
  simp only [upS, decide_eq_true_eq] at h
  have hR : ((Y * 39916800 * Dn ^ 11 + 2 ^ 23 * (6652800 * A ^ 3 * Dn ^ 8 + 7920 * A ^ 7 * Dn ^ 4 +
      A ^ 11) : ℕ) : ℝ) ≤
      ((2 ^ 23 * (39916800 * A * Dn ^ 10 + 332640 * A ^ 5 * Dn ^ 6 + 110 * A ^ 9 * Dn ^ 2) : ℕ) : ℝ) :=
    by exact_mod_cast h
  push_cast at hR
  rw [← hd_def] at hR
  have hid : θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 + θ ^ 9 / 362880 - θ ^ 11 / 39916800 =
      (39916800 * A * d ^ 10 - 6652800 * A ^ 3 * d ^ 8 + 332640 * A ^ 5 * d ^ 6 -
        7920 * A ^ 7 * d ^ 4 + 110 * A ^ 9 * d ^ 2 - A ^ 11) / (39916800 * d ^ 11) := by
    rw [hθ]; field_simp; ring
  have hfin : (Y : ℝ) / 2 ^ 23 ≤
      (39916800 * A * d ^ 10 - 6652800 * A ^ 3 * d ^ 8 + 332640 * A ^ 5 * d ^ 6 -
        7920 * A ^ 7 * d ^ 4 + 110 * A ^ 9 * d ^ 2 - A ^ 11) / (39916800 * d ^ 11) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hR]
  linarith

/-- Pointwise accuracy from `ptOK`. -/
theorem err_of_ptOK (Y q : ℕ) (h : ptOK Y q = true) :
    |(q : ℝ) / 2 ^ 23 - Real.arcsin ((Y : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [ptOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hl⟩, hu⟩ := h
  have hlo := lowS_sound Y _ hl (by omega)
  have hup := upS_sound Y _ hu (by omega)
  rw [Nat.cast_sub h1, Dn_real] at hlo
  rw [Dn_real] at hup
  push_cast at hlo hup
  have e1 : ((8000000 : ℝ) * q - 8388608) / (2 ^ 23 * 8000000) = q / 2 ^ 23 - 1 / 8000000 := by
    field_simp; ring
  have e2 : ((8000000 : ℝ) * q + 8388608) / (2 ^ 23 * 8000000) = q / 2 ^ 23 + 1 / 8000000 := by
    field_simp; ring
  rw [e1] at hlo
  rw [e2] at hup
  rw [abs_le]
  constructor <;> linarith

/-! ## sign-magnitude facts about `z40` -/

theorem absY_pos {A : ℕ} (h : A < 2 ^ 24) : absY A = A := by unfold absY; rw [if_pos h]

theorem absY_neg {A : ℕ} (h1 : 1 ≤ A) (h2 : A ≤ 2 ^ 24) : absY (2 ^ 25 - A) = A := by
  unfold absY; rw [if_neg (by omega)]; omega

theorem z40_pos {A : ℕ} (h : A < 2 ^ 24) : z40 A = ((zMag A) % 2 ^ 25).toNat := by
  simp only [z40, absY_pos h, if_pos h]

theorem z40_neg {A : ℕ} (h1 : 1 ≤ A) (h2 : A ≤ 2 ^ 24) :
    z40 (2 ^ 25 - A) = ((-zMag A) % 2 ^ 25).toNat := by
  simp only [z40, absY_neg h1 h2, if_neg (show ¬ (2 ^ 25 - A < 2 ^ 24) by omega)]

/-- if `z40 A = q` with `1 ≤ q`, the negative code `2^25 − A` maps to `2^25 − q`. -/
theorem z40_neg_eq {A : ℕ} (h1 : 1 ≤ A) (h2 : A < 2 ^ 24) (hq : 1 ≤ z40 A) :
    z40 (2 ^ 25 - A) = 2 ^ 25 - z40 A := by
  rw [z40_neg h1 (by omega)]
  rw [z40_pos h2] at hq ⊢
  generalize zMag A = m at hq ⊢
  omega

/-- **soundness of `posCheck`** (unfolded form of `AccurateOn A A`). -/
theorem posCheck_sound' (A : ℕ) (h : posCheck A = true) : ∀ y : Fin (2 ^ 25),
    (A : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ A →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hA : |twosCompInt y| = A := le_antisymm hh hl
  simp only [posCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hq⟩, hok⟩ := h
  have hq1 : 1 ≤ z40 A := by
    simp only [ptOK, Bool.and_eq_true, decide_eq_true_eq] at hok; omega
  have herr := err_of_ptOK A _ hok
  unfold SatisfiesArcsinAbsError
  rw [show ArcsinPrec.k25.eps = (1.25e-7 : ℝ) from rfl, eps_eq, twosCompFixed_25, twosCompFixed_25,
    twosCompInt_25, twosCompInt_25]
  rw [twosCompInt_25] at hA
  have hy := y.isLt
  by_cases hyp : y.val < 2 ^ 24
  · rw [if_pos hyp] at hA ⊢
    have hyA : y.val = A := by
      rw [abs_of_nonneg (by positivity)] at hA; exact_mod_cast hA
    have hzv : (z40Fin y).val = z40 A := by
      simp only [z40Fin, toFin, hyA]; exact Nat.mod_eq_of_lt (by omega)
    rw [hzv, if_pos hq, hyA]
    push_cast
    exact herr
  · rw [if_neg hyp] at hA ⊢
    have hyA : y.val = 2 ^ 25 - A := by
      rw [abs_of_neg (by omega)] at hA; omega
    have hneg := z40_neg_eq h1 (by omega) hq1
    have hzv : (z40Fin y).val = 2 ^ 25 - z40 A := by
      simp only [z40Fin, toFin, hyA]; rw [hneg]; exact Nat.mod_eq_of_lt (by omega)
    rw [hzv, if_neg (by omega), hyA]
    have e1 : (((2 ^ 25 - z40 A : ℕ) : ℤ) - 2 ^ 25 : ℤ) = -(z40 A : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : (((2 ^ 25 - A : ℕ) : ℤ) - 2 ^ 25 : ℤ) = -(A : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, e2]
    push_cast
    rw [neg_div, neg_div, Real.arcsin_neg, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring,
      abs_neg]
    exact herr

/-! ## symmetry -/

theorem z40_lt (y : ℕ) : z40 y < 2 ^ 25 := by
  simp only [z40]
  generalize zMag (absY y) = m
  split_ifs <;> omega

/-- **oddness of the model** on the valid inputs. -/
theorem z40_odd' : ∀ y : Fin (2 ^ 25), y ∈ arcsinValidInputs 25 → z40Fin (-y) = -z40Fin y := by
  intro y hy
  simp only [arcsinValidInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rw [twosCompInt_25] at hy
  have hyl := y.isLt
  have hval : (y.val < 2 ^ 24 → y.val ≤ 2 ^ 23) ∧ (¬ y.val < 2 ^ 24 → 2 ^ 25 - 2 ^ 23 ≤ y.val) := by
    constructor
    · intro h; rw [if_pos h, abs_of_nonneg (by positivity)] at hy; norm_num at hy; omega
    · intro h; rw [if_neg h, abs_of_neg (by omega)] at hy; norm_num at hy; omega
  apply Fin.ext
  rw [Fin.neg_def, Fin.neg_def]
  simp only [z40Fin, toFin, Nat.mod_eq_of_lt (z40_lt _)]
  by_cases h0 : y.val = 0
  · have hz : z40 0 = 0 := by decide
    simp [h0, hz]
  · -- `-y` as a natural code
    have hny : (2 ^ 25 - y.val) % 2 ^ 25 = 2 ^ 25 - y.val := Nat.mod_eq_of_lt (by omega)
    rw [hny]
    by_cases hyp : y.val < 2 ^ 24
    · have hle := hval.1 hyp
      have e : z40 (2 ^ 25 - y.val) = ((-zMag y.val) % 2 ^ 25).toNat := z40_neg (by omega) (by omega)
      rw [e, z40_pos hyp]
      generalize zMag y.val = m
      omega
    · have hge := hval.2 hyp
      obtain ⟨A, hyv, hA1, hA2⟩ : ∃ A, y.val = 2 ^ 25 - A ∧ 1 ≤ A ∧ A ≤ 2 ^ 23 :=
        ⟨2 ^ 25 - y.val, by omega, by omega, by omega⟩
      rw [hyv, show 2 ^ 25 - (2 ^ 25 - A) = A by omega, z40_neg (by omega) (by omega),
        z40_pos (by omega)]
      generalize zMag A = m
      omega

end LP2Spec.M40.Pf
