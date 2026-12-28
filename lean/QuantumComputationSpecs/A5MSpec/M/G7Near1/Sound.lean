/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Soundness of the band checker `posCheckS` (StatementCheck.lean).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Near1.StatementCheck

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.Ev LP2Spec.M40.Pf

namespace LP2Spec.M40.G7

/-- alternating-series bounds for `sin` on `[0, 2]`, 8 / 11 terms. -/
theorem sin_bounds_8_11 {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 -
        x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000 := by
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
  have hlo := hanti.alternating_series_le_tendsto htend 4
  have hhi := hanti.tendsto_le_alternating_series htend 5
  norm_num [hf, Finset.sum_range_succ, Nat.factorial] at hlo hhi
  constructor <;> linarith

theorem pi_half_lt_two : Real.pi / 2 < 2 := by
  have := Real.pi_lt_d2; norm_num at this; linarith

theorem lowT_sound (Y N : ℕ) (h : lowT Y N = true) :
    (N : ℝ) / Dn ≤ Real.arcsin ((Y : ℝ) / 2 ^ 23) := by
  simp only [lowT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c1, c2⟩ := h
  have hd := Dn_pos
  have hS : (0 : ℝ) < Sc := by rw [Sc_real]; positivity
  set d : ℝ := (Dn : ℝ) with hd_def
  set θ : ℝ := (N : ℝ) / d with hθ
  have h0 : 0 ≤ θ := by positivity
  have hpl := piL_lt
  have hθL : θ ≤ (PiL : ℝ) / (2 * Sc) := by
    rw [hθ, div_le_div_iff₀ hd (by positivity)]
    have : ((2 * Sc * N : ℕ) : ℝ) ≤ ((PiL * Dn : ℕ) : ℝ) := by exact_mod_cast c1
    push_cast at this; linarith
  have hθpi : θ ≤ Real.pi / 2 := by linarith
  have hmem : θ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hθpi⟩
  rw [Real.le_arcsin_iff_sin_le' hmem]
  have hs := (sin_bounds_8_11 h0 (by linarith [pi_half_lt_two])).2
  have hR : ((2 ^ 23 * (51090942171709440000 * N * Dn ^ 20 + 425757851430912000 * N ^ 5 * Dn ^ 16 +
        140792940288000 * N ^ 9 * Dn ^ 12 + 8204716800 * N ^ 13 * Dn ^ 8 + 143640 * N ^ 17 * Dn ^ 4 +
        N ^ 21) : ℕ) : ℝ) ≤
      ((Y * 51090942171709440000 * Dn ^ 21 +
        2 ^ 23 * (8515157028618240000 * N ^ 3 * Dn ^ 18 + 10137091700736000 * N ^ 7 * Dn ^ 14 +
          1279935820800 * N ^ 11 * Dn ^ 10 + 39070080 * N ^ 15 * Dn ^ 6 + 420 * N ^ 19 * Dn ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast c2
  push_cast at hR
  rw [← hd_def] at hR
  have hid : θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 + θ ^ 9 / 362880 - θ ^ 11 / 39916800 +
        θ ^ 13 / 6227020800 - θ ^ 15 / 1307674368000 + θ ^ 17 / 355687428096000 -
        θ ^ 19 / 121645100408832000 + θ ^ 21 / 51090942171709440000 =
      (51090942171709440000 * N * d ^ 20 - 8515157028618240000 * N ^ 3 * d ^ 18 +
        425757851430912000 * N ^ 5 * d ^ 16 - 10137091700736000 * N ^ 7 * d ^ 14 +
        140792940288000 * N ^ 9 * d ^ 12 - 1279935820800 * N ^ 11 * d ^ 10 +
        8204716800 * N ^ 13 * d ^ 8 - 39070080 * N ^ 15 * d ^ 6 + 143640 * N ^ 17 * d ^ 4 -
        420 * N ^ 19 * d ^ 2 + N ^ 21) / (51090942171709440000 * d ^ 21) := by
    rw [hθ]; field_simp; ring
  have hfin : (51090942171709440000 * N * d ^ 20 - 8515157028618240000 * N ^ 3 * d ^ 18 +
        425757851430912000 * N ^ 5 * d ^ 16 - 10137091700736000 * N ^ 7 * d ^ 14 +
        140792940288000 * N ^ 9 * d ^ 12 - 1279935820800 * N ^ 11 * d ^ 10 +
        8204716800 * N ^ 13 * d ^ 8 - 39070080 * N ^ 15 * d ^ 6 + 143640 * N ^ 17 * d ^ 4 -
        420 * N ^ 19 * d ^ 2 + N ^ 21) / (51090942171709440000 * d ^ 21) ≤ (Y : ℝ) / 2 ^ 23 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hR]
  linarith

theorem upT_sound (Y N : ℕ) (h : upT Y N = true) :
    Real.arcsin ((Y : ℝ) / 2 ^ 23) ≤ (N : ℝ) / Dn := by
  have hd := Dn_pos
  have hS : (0 : ℝ) < Sc := by rw [Sc_real]; positivity
  set d : ℝ := (Dn : ℝ) with hd_def
  set θ : ℝ := (N : ℝ) / d with hθ
  have hph := piH_gt
  by_cases hbig : Real.pi / 2 ≤ θ
  · exact le_trans (Real.arcsin_le_pi_div_two _) hbig
  push_neg at hbig
  simp only [upT, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with c4 | c6
  · exfalso
    have : (PiH : ℝ) / (2 * Sc) ≤ θ := by
      rw [hθ, div_le_div_iff₀ (by positivity) hd]
      have : ((PiH * Dn : ℕ) : ℝ) ≤ ((2 * Sc * N : ℕ) : ℝ) := by exact_mod_cast c4
      push_cast at this; linarith
    linarith
  · have h0 : 0 ≤ θ := by positivity
    have hmem : θ ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hbig⟩
    rw [Real.arcsin_le_iff_le_sin' hmem]
    have hs := (sin_bounds_8_11 h0 (by linarith [pi_half_lt_two])).1
    have hR : ((Y * 1307674368000 * Dn ^ 15 +
        2 ^ 23 * (217945728000 * N ^ 3 * Dn ^ 12 + 259459200 * N ^ 7 * Dn ^ 8 + 32760 * N ^ 11 * Dn ^ 4 +
          N ^ 15) : ℕ) : ℝ) ≤
      ((2 ^ 23 * (1307674368000 * N * Dn ^ 14 + 10897286400 * N ^ 5 * Dn ^ 10 + 3603600 * N ^ 9 * Dn ^ 6 +
        210 * N ^ 13 * Dn ^ 2) : ℕ) : ℝ) := by exact_mod_cast c6
    push_cast at hR
    rw [← hd_def] at hR
    have hid : θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 + θ ^ 9 / 362880 - θ ^ 11 / 39916800 +
        θ ^ 13 / 6227020800 - θ ^ 15 / 1307674368000 =
        (1307674368000 * N * d ^ 14 - 217945728000 * N ^ 3 * d ^ 12 + 10897286400 * N ^ 5 * d ^ 10 -
          259459200 * N ^ 7 * d ^ 8 + 3603600 * N ^ 9 * d ^ 6 - 32760 * N ^ 11 * d ^ 4 +
          210 * N ^ 13 * d ^ 2 - N ^ 15) / (1307674368000 * d ^ 15) := by
      rw [hθ]; field_simp; ring
    have hfin : (Y : ℝ) / 2 ^ 23 ≤
        (1307674368000 * N * d ^ 14 - 217945728000 * N ^ 3 * d ^ 12 + 10897286400 * N ^ 5 * d ^ 10 -
          259459200 * N ^ 7 * d ^ 8 + 3603600 * N ^ 9 * d ^ 6 - 32760 * N ^ 11 * d ^ 4 +
          210 * N ^ 13 * d ^ 2 - N ^ 15) / (1307674368000 * d ^ 15) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hR]
    linarith

theorem err_of_okT (Y q : ℕ) (h : okT Y q = true) :
    |(q : ℝ) / 2 ^ 23 - Real.arcsin ((Y : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hl⟩, hu⟩ := h
  have hlo := lowT_sound Y _ hl
  have hup := upT_sound Y _ hu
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

/-- soundness of `posCheckS` (unfolded `AccurateOn A A`), as `Pf.posCheckN_sound`. -/
theorem posCheckS_sound' (A : ℕ) (h : posCheckS A = true) : ∀ y : Fin (2 ^ 25),
    (A : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ A →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hA : |twosCompInt y| = A := le_antisymm hh hl
  simp only [posCheckS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hq⟩, hok⟩ := h
  have hq1 : 1 ≤ z40 A := by
    simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at hok; omega
  have herr := err_of_okT A _ hok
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

/-- unfolded `AccurateOn lo (lo + n - 1)` from `posCheckS` on the range. -/
theorem accurate_of_posCheckS (lo n : ℕ) (h : ∀ j, j < n → posCheckS (lo + j) = true) :
    ∀ y : Fin (2 ^ 25), (lo : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ (lo : ℤ) + n - 1 →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  have hc := h (A - lo) (by omega)
  rw [show lo + (A - lo) = A by omega] at hc
  exact posCheckS_sound' A hc y (by rw [hA]) (by rw [hA])

end LP2Spec.M40.G7
