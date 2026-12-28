/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

A per-magnitude kernel test for |y| → 1 (relaxed cell cid 17 and singular cell cid 0), where
`posCheck` (sine series, θ ≤ 3/2) cannot hold. Writing θ = π/2 − φ, `sin θ = cos φ`; π is enclosed
by Mathlib's 20-digit bounds `Real.pi_gt_d20`, `Real.pi_lt_d20`, and `cos φ` by `Real.cos_bound`
(upper) and `Real.one_sub_sq_div_two_le_cos` (lower).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Sound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.Ev

namespace LP2Spec.M40.Pf

/-- π scale and the 20-digit enclosure `PiL / 10^20 < π < PiH / 10^20` -/
def Sc : ℕ := 10 ^ 20
def PiL : ℕ := 314159265358979323846
def PiH : ℕ := 314159265358979323847
def denN : ℕ := 2 * Sc * Dn

/-- lower certificate for `θ = N / D`: with `a = PiL/(2 Sc) − θ ∈ [0, 1]`,
`1 − a²/2 + 5 a⁴ / 96 ≤ Y / 2^23` (so `sin θ = cos (π/2 − θ) ≤ cos a ≤ Y / 2^23`). -/
def lowC (Y N : ℕ) : Bool :=
  decide (2 * Sc * N ≤ PiL * Dn) && decide (PiL * Dn - 2 * Sc * N ≤ denN) &&
    decide (2 ^ 23 * (96 * denN ^ 4 + 5 * (PiL * Dn - 2 * Sc * N) ^ 4) ≤
      Y * 96 * denN ^ 4 + 2 ^ 23 * 48 * (PiL * Dn - 2 * Sc * N) ^ 2 * denN ^ 2)

/-- upper certificate for `θ = N / D`: either `θ ≥ PiH/(2 Sc) > π/2`, or with
`b = PiH/(2 Sc) − θ > 0`, `Y / 2^23 ≤ 1 − b²/2` (so `Y / 2^23 ≤ cos (π/2 − θ) = sin θ`). -/
def upC (Y N : ℕ) : Bool :=
  decide (PiH * Dn ≤ 2 * Sc * N) ||
    decide (Y * 2 * denN ^ 2 + 2 ^ 23 * (PiH * Dn - 2 * Sc * N) ^ 2 ≤ 2 ^ 23 * 2 * denN ^ 2)

def nearOK (Y q : ℕ) : Bool :=
  decide (8388608 ≤ 8000000 * q) && lowC Y (8000000 * q - 8388608) && upC Y (8000000 * q + 8388608)

/-- the |y| → 1 per-magnitude test on the model -/
def posCheckN (A : ℕ) : Bool :=
  let q := z40 A
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && nearOK A q

theorem Sc_real : (Sc : ℝ) = 10 ^ 20 := by unfold Sc; push_cast; ring

theorem piL_lt : (PiL : ℝ) / (2 * Sc) < Real.pi / 2 := by
  have := Real.pi_gt_d20
  rw [Sc_real]; unfold PiL; push_cast
  rw [div_lt_iff₀ (by positivity)]; norm_num at this ⊢; linarith

theorem piH_gt : Real.pi / 2 < (PiH : ℝ) / (2 * Sc) := by
  have := Real.pi_lt_d20
  rw [Sc_real]; unfold PiH; push_cast
  rw [lt_div_iff₀ (by positivity)]; norm_num at this ⊢; linarith

theorem lowC_sound (Y N : ℕ) (h : lowC Y N = true) :
    (N : ℝ) / Dn ≤ Real.arcsin ((Y : ℝ) / 2 ^ 23) := by
  simp only [lowC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨c1, c2⟩, c3⟩ := h
  have hd := Dn_pos
  have hS : (0 : ℝ) < Sc := by rw [Sc_real]; positivity
  have hden : (denN : ℝ) = 2 * Sc * Dn := by unfold denN; push_cast; ring
  have hdpos : (0 : ℝ) < denN := by rw [hden]; positivity
  set an : ℕ := PiL * Dn - 2 * Sc * N with han
  have hanR : (an : ℝ) = PiL * Dn - 2 * Sc * N := by
    rw [han, Nat.cast_sub c1]; push_cast; ring
  set θ : ℝ := (N : ℝ) / Dn with hθ
  set a : ℝ := (an : ℝ) / denN with ha
  have ha_eq : a = (PiL : ℝ) / (2 * Sc) - θ := by
    rw [ha, hθ, hanR, hden]; field_simp
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hdpos]; exact_mod_cast c2
  have hθ0 : 0 ≤ θ := by positivity
  have hpl := piL_lt
  have hθpi : θ ≤ Real.pi / 2 := by linarith
  have hmem : θ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hθpi⟩
  rw [Real.le_arcsin_iff_sin_le' hmem]
  have hsc : Real.sin θ = Real.cos (Real.pi / 2 - θ) := (Real.cos_pi_div_two_sub θ).symm
  have hcos1 : Real.cos (Real.pi / 2 - θ) ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos]) (by linarith)
  have hcb := Real.cos_bound (show |a| ≤ 1 by rw [abs_of_nonneg ha0]; exact ha1)
  rw [abs_of_nonneg ha0] at hcb
  have hcos2 : Real.cos a ≤ 1 - a ^ 2 / 2 + a ^ 4 * (5 / 96) := by
    have := (abs_le.mp hcb).2; linarith
  have hR : ((2 ^ 23 * (96 * denN ^ 4 + 5 * an ^ 4) : ℕ) : ℝ) ≤
      ((Y * 96 * denN ^ 4 + 2 ^ 23 * 48 * an ^ 2 * denN ^ 2 : ℕ) : ℝ) := by exact_mod_cast c3
  push_cast at hR
  have hfin : 1 - a ^ 2 / 2 + a ^ 4 * (5 / 96) ≤ (Y : ℝ) / 2 ^ 23 := by
    have e : 1 - a ^ 2 / 2 + a ^ 4 * (5 / 96) =
        (96 * (denN : ℝ) ^ 4 - 48 * (an : ℝ) ^ 2 * (denN : ℝ) ^ 2 + 5 * (an : ℝ) ^ 4) /
          (96 * (denN : ℝ) ^ 4) := by
      rw [ha]; field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hR]
  linarith

theorem upC_sound (Y N : ℕ) (h : upC Y N = true) :
    Real.arcsin ((Y : ℝ) / 2 ^ 23) ≤ (N : ℝ) / Dn := by
  have hd := Dn_pos
  have hS : (0 : ℝ) < Sc := by rw [Sc_real]; positivity
  have hden : (denN : ℝ) = 2 * Sc * Dn := by unfold denN; push_cast; ring
  have hdpos : (0 : ℝ) < denN := by rw [hden]; positivity
  set θ : ℝ := (N : ℝ) / Dn with hθ
  have hph := piH_gt
  by_cases hbig : Real.pi / 2 ≤ θ
  · exact le_trans (Real.arcsin_le_pi_div_two _) hbig
  push_neg at hbig
  simp only [upC, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with c4 | c6
  · exfalso
    have : (PiH : ℝ) / (2 * Sc) ≤ θ := by
      rw [hθ, div_le_div_iff₀ (by positivity) hd]
      have : ((PiH * Dn : ℕ) : ℝ) ≤ ((2 * Sc * N : ℕ) : ℝ) := by exact_mod_cast c4
      push_cast at this; linarith
    linarith
  · have c5 : 2 * Sc * N ≤ PiH * Dn := by
      by_contra hc
      push_neg at hc
      have : (PiH : ℝ) / (2 * Sc) ≤ θ := by
        rw [hθ, div_le_div_iff₀ (by positivity) hd]
        have : ((PiH * Dn : ℕ) : ℝ) ≤ ((2 * Sc * N : ℕ) : ℝ) := by exact_mod_cast hc.le
        push_cast at this; linarith
      linarith
    set bn : ℕ := PiH * Dn - 2 * Sc * N with hbn
    have hbnR : (bn : ℝ) = PiH * Dn - 2 * Sc * N := by
      rw [hbn, Nat.cast_sub c5]; push_cast; ring
    set b : ℝ := (bn : ℝ) / denN with hb
    have hb_eq : b = (PiH : ℝ) / (2 * Sc) - θ := by
      rw [hb, hθ, hbnR, hden]; field_simp
    set φ : ℝ := Real.pi / 2 - θ with hφ
    have hφ0 : 0 < φ := by linarith
    have hφb : φ ≤ b := by linarith
    have hmem : θ ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by have : 0 ≤ θ := by positivity
          linarith [Real.pi_pos], hbig⟩
    rw [Real.arcsin_le_iff_le_sin' hmem]
    have hsc : Real.sin θ = Real.cos φ := (Real.cos_pi_div_two_sub θ).symm
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ)
    have hsq : φ ^ 2 ≤ b ^ 2 := by nlinarith
    have hR : ((Y * 2 * denN ^ 2 + 2 ^ 23 * bn ^ 2 : ℕ) : ℝ) ≤ ((2 ^ 23 * 2 * denN ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast c6
    push_cast at hR
    have hfin : (Y : ℝ) / 2 ^ 23 ≤ 1 - b ^ 2 / 2 := by
      have e : 1 - b ^ 2 / 2 = (2 * (denN : ℝ) ^ 2 - (bn : ℝ) ^ 2) / (2 * (denN : ℝ) ^ 2) := by
        rw [hb]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hR]
    rw [hsc]; linarith

theorem err_of_nearOK (Y q : ℕ) (h : nearOK Y q = true) :
    |(q : ℝ) / 2 ^ 23 - Real.arcsin ((Y : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [nearOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hl⟩, hu⟩ := h
  have hlo := lowC_sound Y _ hl
  have hup := upC_sound Y _ hu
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

/-- soundness of `posCheckN` (unfolded `AccurateOn A A`), as `posCheck_sound'`. -/
theorem posCheckN_sound (A : ℕ) (h : posCheckN A = true) : ∀ y : Fin (2 ^ 25),
    (A : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ A →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hA : |twosCompInt y| = A := le_antisymm hh hl
  simp only [posCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hq⟩, hok⟩ := h
  have hq1 : 1 ≤ z40 A := by
    simp only [nearOK, Bool.and_eq_true, decide_eq_true_eq] at hok; omega
  have herr := err_of_nearOK A _ hok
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

/-- unfolded `AccurateOn lo (lo + n - 1)` from `posCheckN` on the range. -/
theorem accurate_of_posCheckN (lo n : ℕ) (h : ∀ j, j < n → posCheckN (lo + j) = true) :
    ∀ y : Fin (2 ^ 25), (lo : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ (lo : ℤ) + n - 1 →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  have hc := h (A - lo) (by omega)
  rw [show lo + (A - lo) = A by omega] at hc
  exact posCheckN_sound A hc y (by rw [hA]) (by rw [hA])

/-! ## the two cells (kernel evaluation of `posCheckN`) -/

theorem relaxed_chk : checkTree posCheckN 4 8388465 = true := by decide +kernel

theorem singular_chk : checkTree posCheckN 1 8388607 = true := by decide +kernel

theorem relaxed_cell' : ∀ y : Fin (2 ^ 25), (8388465 : ℤ) ≤ |twosCompInt y| →
    |twosCompInt y| ≤ 8388480 → SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  exact accurate_of_posCheckN 8388465 16 (checkTree_spec _ 4 _ relaxed_chk) y (by exact_mod_cast hl)
    (by push_cast; omega)

theorem singular_cell' : ∀ y : Fin (2 ^ 25), (8388607 : ℤ) ≤ |twosCompInt y| →
    |twosCompInt y| ≤ 8388608 → SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  exact accurate_of_posCheckN 8388607 2 (checkTree_spec _ 1 _ singular_chk) y (by exact_mod_cast hl)
    (by push_cast; omega)

end LP2Spec.M40.Pf
