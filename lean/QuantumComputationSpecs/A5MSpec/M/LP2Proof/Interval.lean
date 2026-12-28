/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Interval enclosure certificate (measurement of "analytic interval proof"). On a magnitude interval
`[a, b]`, if every model output lies in `[qmin, qmax]` and `qmax/2^23 − ε ≤ arcsin(a/2^23)`,
`arcsin(b/2^23) ≤ qmin/2^23 + ε` (one sine-series test each, by `lowS` / `upS`), then every point of
`[a, b]` is accurate (arcsin is monotone). The sine bounds are evaluated twice per interval instead
of once per point; the price is the interval slack.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Cell279

@[expose] public section

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.Ev

namespace LP2Spec.M40.Pf

/-- the analytic part, once per interval -/
def ivEnds (a b qmin qmax : ℕ) : Bool :=
  decide (8388608 ≤ 8000000 * qmin) && decide (qmin ≤ qmax) &&
    decide (2 * (8000000 * qmax + 8388608) ≤ 3 * Dn) &&
    lowS a (8000000 * qmax - 8388608) && upS b (8000000 * qmin + 8388608)

/-- the pointwise part: only the model output and two comparisons -/
def ivPt (qmin qmax A : ℕ) : Bool :=
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (z40 A < 2 ^ 24) &&
    decide (qmin ≤ z40 A) && decide (z40 A ≤ qmax)

theorem err_of_iv (a b qmin qmax A : ℕ) (he : ivEnds a b qmin qmax = true) (ha : a ≤ A) (hb : A ≤ b)
    (q : ℕ) (hq1 : qmin ≤ q) (hq2 : q ≤ qmax) :
    |(q : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [ivEnds, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨h1, h12⟩, h2⟩, hl⟩, hu⟩ := he
  have hA1 : 2 * (8000000 * qmax - 8388608) ≤ 3 * Dn := le_trans (by omega) h2
  have hA2 : 2 * (8000000 * qmin + 8388608) ≤ 3 * Dn :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 8000000 h12) 8388608)) h2
  have h1' : 8388608 ≤ 8000000 * qmax := by
    clear h2 hA1 hA2 hl hu; omega
  have hlo := lowS_sound a _ hl hA1
  have hup := upS_sound b _ hu hA2
  rw [Nat.cast_sub h1', Dn_real] at hlo
  rw [Dn_real] at hup
  push_cast at hlo hup
  have e1 : ((8000000 : ℝ) * qmax - 8388608) / (2 ^ 23 * 8000000) = qmax / 2 ^ 23 - 1 / 8000000 := by
    field_simp; ring
  have e2 : ((8000000 : ℝ) * qmin + 8388608) / (2 ^ 23 * 8000000) = qmin / 2 ^ 23 + 1 / 8000000 := by
    field_simp; ring
  rw [e1] at hlo
  rw [e2] at hup
  have m1 : Real.arcsin ((a : ℝ) / 2 ^ 23) ≤ Real.arcsin ((A : ℝ) / 2 ^ 23) :=
    Real.monotone_arcsin (by gcongr)
  have m2 : Real.arcsin ((A : ℝ) / 2 ^ 23) ≤ Real.arcsin ((b : ℝ) / 2 ^ 23) :=
    Real.monotone_arcsin (by gcongr)
  have q1 : (qmin : ℝ) ≤ q := by exact_mod_cast hq1
  have q2 : (q : ℝ) ≤ qmax := by exact_mod_cast hq2
  have d1 : (qmin : ℝ) / 2 ^ 23 ≤ q / 2 ^ 23 := by gcongr
  have d2 : (q : ℝ) / 2 ^ 23 ≤ qmax / 2 ^ 23 := by gcongr
  rw [abs_le]
  constructor <;> linarith

/-- accuracy of both signs from a pointwise error bound on the positive magnitude -/
theorem sat_of_err (A : ℕ) (h1 : 1 ≤ A) (h2 : A ≤ 2 ^ 23) (hq : z40 A < 2 ^ 24) (hq1 : 1 ≤ z40 A)
    (herr : |((z40 A : ℕ) : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000) :
    ∀ y : Fin (2 ^ 25), |twosCompInt y| = A →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hA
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

/-- **interval certificate**: unfolded `AccurateOn lo (lo + n − 1)`. -/
theorem accurate_of_iv (lo n qmin qmax : ℕ) (hn : 1 ≤ n)
    (he : ivEnds lo (lo + n - 1) qmin qmax = true)
    (h : ∀ j, j < n → ivPt qmin qmax (lo + j) = true) : ∀ y : Fin (2 ^ 25),
    (lo : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ (lo : ℤ) + n - 1 →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  have hc := h (A - lo) (by omega)
  rw [show lo + (A - lo) = A by omega] at hc
  simp only [ivPt, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, hq⟩, hq1⟩, hq2⟩ := hc
  have hmin : 1 ≤ qmin := by
    simp only [ivEnds, Bool.and_eq_true, decide_eq_true_eq] at he; omega
  exact sat_of_err A h1 h2 hq (by omega)
    (err_of_iv lo (lo + n - 1) qmin qmax A he (by omega) (by omega) _ hq1 hq2) y hA

end LP2Spec.M40.Pf

/-! ## variant 2: the linear part removed

With `g(A) = z(A) − A` and `h(A) = 2^23 arcsin(A/2^23) − A` increasing (`sin` is 1-Lipschitz):
`z(A) + a ≤ A + Qa` (i.e. `g ≤ Qa − a`) and `A + Qb ≤ z(A) + b` (i.e. `g ≥ Qb − b`) on `[a, b]`, plus
`Qa/2^23 − ε ≤ arcsin(a/2^23)` and `arcsin(b/2^23) ≤ Qb/2^23 + ε`. -/

namespace LP2Spec.M40.Pf

theorem arcsin_sub_ge {x y : ℝ} (h0 : -1 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    y - x ≤ Real.arcsin y - Real.arcsin x := by
  have hl := Real.abs_sin_sub_sin_le (Real.arcsin y) (Real.arcsin x)
  rw [Real.sin_arcsin (by linarith) h1, Real.sin_arcsin h0 (by linarith)] at hl
  have hm : Real.arcsin x ≤ Real.arcsin y := Real.monotone_arcsin hxy
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hl
  exact hl

def iv2Ends (a b Qa Qb : ℕ) : Bool :=
  decide (8388608 ≤ 8000000 * Qa) && decide (2 * (8000000 * Qa + 8388608) ≤ 3 * Dn) &&
    decide (2 * (8000000 * Qb + 8388608) ≤ 3 * Dn) && decide (a ≤ b) && decide (b ≤ 2 ^ 23) &&
    lowS a (8000000 * Qa - 8388608) && upS b (8000000 * Qb + 8388608)

/-- pointwise part for a given model output `q` -/
def iv2Q (a b Qa Qb A q : ℕ) : Bool :=
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && decide (1 ≤ q) &&
    decide (q + a ≤ A + Qa) && decide (A + Qb ≤ q + b)

def iv2Pt (a b Qa Qb A : ℕ) : Bool := iv2Q a b Qa Qb A (z40 A)

theorem err_of_iv2 (a b Qa Qb A q : ℕ) (he : iv2Ends a b Qa Qb = true) (ha : a ≤ A) (hb : A ≤ b)
    (hq1 : q + a ≤ A + Qa) (hq2 : A + Qb ≤ q + b) :
    |(q : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [iv2Ends, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hab⟩, hb23⟩, hl⟩, hu⟩ := he
  have hA1 : 2 * (8000000 * Qa - 8388608) ≤ 3 * Dn := le_trans (by omega) h2
  have hlo := lowS_sound a _ hl hA1
  have hup := upS_sound b _ hu h3
  rw [Nat.cast_sub h1, Dn_real] at hlo
  rw [Dn_real] at hup
  push_cast at hlo hup
  have e1 : ((8000000 : ℝ) * Qa - 8388608) / (2 ^ 23 * 8000000) = Qa / 2 ^ 23 - 1 / 8000000 := by
    field_simp; ring
  have e2 : ((8000000 : ℝ) * Qb + 8388608) / (2 ^ 23 * 8000000) = Qb / 2 ^ 23 + 1 / 8000000 := by
    field_simp; ring
  rw [e1] at hlo
  rw [e2] at hup
  have hbR : (b : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hb23
  have haR : (a : ℝ) ≤ A := by exact_mod_cast ha
  have hAR : (A : ℝ) ≤ b := by exact_mod_cast hb
  have l1 := arcsin_sub_ge (x := (a : ℝ) / 2 ^ 23) (y := (A : ℝ) / 2 ^ 23)
    (by have : (0 : ℝ) ≤ a / 2 ^ 23 := by positivity
        linarith) (by gcongr) (by rw [div_le_one (by positivity)]; linarith)
  have l2 := arcsin_sub_ge (x := (A : ℝ) / 2 ^ 23) (y := (b : ℝ) / 2 ^ 23)
    (by have : (0 : ℝ) ≤ A / 2 ^ 23 := by positivity
        linarith) (by gcongr) (by rw [div_le_one (by positivity)]; linarith)
  have c1 : (q : ℝ) + a ≤ A + Qa := by exact_mod_cast hq1
  have c2 : (A : ℝ) + Qb ≤ q + b := by exact_mod_cast hq2
  have d1 : (q : ℝ) / 2 ^ 23 ≤ (A : ℝ) / 2 ^ 23 - a / 2 ^ 23 + Qa / 2 ^ 23 := by
    have h := div_le_div_of_nonneg_right (show (q : ℝ) ≤ A - a + Qa by linarith)
      (show (0 : ℝ) ≤ 2 ^ 23 by positivity)
    rw [show ((A : ℝ) - a + Qa) / 2 ^ 23 = A / 2 ^ 23 - a / 2 ^ 23 + Qa / 2 ^ 23 by ring] at h
    exact h
  have d2 : (A : ℝ) / 2 ^ 23 + Qb / 2 ^ 23 - b / 2 ^ 23 ≤ (q : ℝ) / 2 ^ 23 := by
    have h := div_le_div_of_nonneg_right (show (A : ℝ) + Qb - b ≤ q by linarith)
      (show (0 : ℝ) ≤ 2 ^ 23 by positivity)
    rw [show ((A : ℝ) + Qb - b) / 2 ^ 23 = A / 2 ^ 23 + Qb / 2 ^ 23 - b / 2 ^ 23 by ring] at h
    exact h
  rw [abs_le]
  constructor <;> linarith

/-- **interval certificate, variant 2** (unfolded `AccurateOn a b`), pointwise part for any `zq`
equal to the model on `[a, b]`. -/
theorem accurate_of_iv2 (a b Qa Qb : ℕ) (he : iv2Ends a b Qa Qb = true)
    (h : ∀ A, a ≤ A → A ≤ b → iv2Pt a b Qa Qb A = true) : ∀ y : Fin (2 ^ 25),
    (a : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ (b : ℤ) →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  have hc := h A (by exact_mod_cast hl) (by exact_mod_cast hh)
  simp only [iv2Pt, iv2Q, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hq⟩, hq1⟩, c1⟩, c2⟩ := hc
  exact sat_of_err A h1 h2 hq hq1
    (err_of_iv2 a b Qa Qb A _ he (by exact_mod_cast hl) (by exact_mod_cast hh) c1 c2) y hA

end LP2Spec.M40.Pf
