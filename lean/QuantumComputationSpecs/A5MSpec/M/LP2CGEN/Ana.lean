/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Analytic part of the generalized block argument (no model arithmetic here). Proof-side file (not
part of any statement). Generalizes LP2C `Analytic.lean` (`block_sound`):
* sine series 8 / 11 terms (record `G7.sin_bounds_8_11`) instead of P5 / P7, so that θ up to 3/2 is
  covered;
* the stride `st`, the number of points `Dm + 1`, and the slope `sl` of the model bound are
  arguments;
* the upper side uses concavity of `sin` through the mirrored point `θe` (no tangent, no `cos`).

For magnitudes `A = Aj − st d` (d = 0..Dm) with model output `A + g` where `Tlo0 − sl d ≤ 2^19 (A +
g) ≤ Thi0 − sl d`, accuracy follows from four polynomial inequalities (`polyOK`). θ = n / Q with Q =
2^42 · 15625; `1/8000000 = 2^33 / Q`, `A / 2^23 = 8192000000 A / Q`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Near1.Sound
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs

namespace LP2Spec.M40.CG

/-- common denominator `2^42 · 15625` -/
def Qn : ℕ := 68719476736000000

theorem Qn_real : ((Qn : ℕ) : ℝ) = 68719476736000000 := by unfold Qn; push_cast; ring

theorem Qn_pos : (0 : ℝ) < ((Qn : ℕ) : ℝ) := by rw [Qn_real]; norm_num

/-- positive / negative terms of `21! q^21 · Sup (n / q)` (11-term sine series, upper bound) -/
def supP (n q : ℕ) : ℕ :=
  51090942171709440000 * n * q ^ 20 + 425757851430912000 * n ^ 5 * q ^ 16 + 140792940288000 * n ^ 9 * q ^ 12 +
    8204716800 * n ^ 13 * q ^ 8 + 143640 * n ^ 17 * q ^ 4 + n ^ 21
def supM (n q : ℕ) : ℕ :=
  8515157028618240000 * n ^ 3 * q ^ 18 + 10137091700736000 * n ^ 7 * q ^ 14 + 1279935820800 * n ^ 11 * q ^ 10 +
    39070080 * n ^ 15 * q ^ 6 + 420 * n ^ 19 * q ^ 2

/-- positive / negative terms of `15! q^15 · Slo (n / q)` (8-term sine series, lower bound) -/
def sloP (n q : ℕ) : ℕ :=
  1307674368000 * n * q ^ 14 + 10897286400 * n ^ 5 * q ^ 10 + 3603600 * n ^ 9 * q ^ 6 + 210 * n ^ 13 * q ^ 2
def sloM (n q : ℕ) : ℕ :=
  217945728000 * n ^ 3 * q ^ 12 + 259459200 * n ^ 7 * q ^ 8 + 32760 * n ^ 11 * q ^ 4 + n ^ 15

noncomputable def Sup (t : ℝ) : ℝ :=
  t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
    t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 + t ^ 17 / 355687428096000 -
    t ^ 19 / 121645100408832000 + t ^ 21 / 51090942171709440000

noncomputable def Slo (t : ℝ) : ℝ :=
  t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
    t ^ 13 / 6227020800 - t ^ 15 / 1307674368000

theorem sin_le_Sup {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : Real.sin t ≤ Sup t := by
  have := (G7.sin_bounds_8_11 h0 h2).2
  unfold Sup; linarith

theorem Slo_le_sin {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : Slo t ≤ Real.sin t := by
  have := (G7.sin_bounds_8_11 h0 h2).1
  unfold Slo; linarith

theorem Sup_div (n q : ℝ) (hq : 0 < q) :
    Sup (n / q) = ((51090942171709440000 * n * q ^ 20 + 425757851430912000 * n ^ 5 * q ^ 16 + 140792940288000 * n ^ 9 * q ^ 12 +
      8204716800 * n ^ 13 * q ^ 8 + 143640 * n ^ 17 * q ^ 4 + n ^ 21) -
      (8515157028618240000 * n ^ 3 * q ^ 18 + 10137091700736000 * n ^ 7 * q ^ 14 + 1279935820800 * n ^ 11 * q ^ 10 +
      39070080 * n ^ 15 * q ^ 6 + 420 * n ^ 19 * q ^ 2)) / (51090942171709440000 * q ^ 21) := by
  unfold Sup
  field_simp
  ring

theorem Slo_div (n q : ℝ) (hq : 0 < q) :
    Slo (n / q) = ((1307674368000 * n * q ^ 14 + 10897286400 * n ^ 5 * q ^ 10 + 3603600 * n ^ 9 * q ^ 6 + 210 * n ^ 13 * q ^ 2) -
      (217945728000 * n ^ 3 * q ^ 12 + 259459200 * n ^ 7 * q ^ 8 + 32760 * n ^ 11 * q ^ 4 + n ^ 15)) / (1307674368000 * q ^ 15) := by
  unfold Slo
  field_simp
  ring

/-- the four polynomial inequalities (all in ℕ, positive and negative terms on separate sides) -/
def polyOK (a0 ae b0 b1 x0 x1 : ℕ) : Bool :=
  decide (supP a0 Qn ≤ supM a0 Qn + x0 * (51090942171709440000 * Qn ^ 20)) &&
  decide (2 * supP a0 Qn + sloM ae Qn * (39070080 * Qn ^ 6) ≤
    2 * supM a0 Qn + sloP ae Qn * (39070080 * Qn ^ 6) + x1 * (51090942171709440000 * Qn ^ 20)) &&
  decide (x0 * (1307674368000 * Qn ^ 14) + sloM b0 Qn ≤ sloP b0 Qn) &&
  decide (x1 * (1307674368000 * Qn ^ 14) + sloM b1 Qn ≤ sloP b1 Qn)

theorem polyOK_nat (a0 ae b0 b1 x0 x1 : ℕ) (h : polyOK a0 ae b0 b1 x0 x1 = true) :
    Sup ((a0 : ℝ) / Qn) ≤ (x0 : ℝ) / Qn ∧ 2 * Sup ((a0 : ℝ) / Qn) - Slo ((ae : ℝ) / Qn) ≤ (x1 : ℝ) / Qn ∧
    (x0 : ℝ) / Qn ≤ Slo ((b0 : ℝ) / Qn) ∧ (x1 : ℝ) / Qn ≤ Slo ((b1 : ℝ) / Qn) := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
  have hq := Qn_pos
  have r1 : ((supP a0 Qn : ℕ) : ℝ) ≤ ((supM a0 Qn + x0 * (51090942171709440000 * Qn ^ 20) : ℕ) : ℝ) := by
    exact_mod_cast c1
  have r2 : ((2 * supP a0 Qn + sloM ae Qn * (39070080 * Qn ^ 6) : ℕ) : ℝ) ≤
      ((2 * supM a0 Qn + sloP ae Qn * (39070080 * Qn ^ 6) + x1 * (51090942171709440000 * Qn ^ 20) : ℕ) : ℝ) := by
    exact_mod_cast c2
  have r3 : ((x0 * (1307674368000 * Qn ^ 14) + sloM b0 Qn : ℕ) : ℝ) ≤ ((sloP b0 Qn : ℕ) : ℝ) := by
    exact_mod_cast c3
  have r4 : ((x1 * (1307674368000 * Qn ^ 14) + sloM b1 Qn : ℕ) : ℝ) ≤ ((sloP b1 Qn : ℕ) : ℝ) := by
    exact_mod_cast c4
  simp only [supP, supM, sloP, sloM] at r1 r2 r3 r4
  push_cast at r1 r2 r3 r4
  generalize ((Qn : ℕ) : ℝ) = q at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Sup_div _ _ hq, show (x0 : ℝ) / q = (x0 * (51090942171709440000 * q ^ 20)) / (51090942171709440000 * q ^ 21) by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [Sup_div _ _ hq, Slo_div _ _ hq, show (x1 : ℝ) / q = (x1 * (51090942171709440000 * q ^ 20)) / (51090942171709440000 * q ^ 21) by
      field_simp, ← sub_nonneg]
    have e : ∀ P M SP SM X : ℝ, X / (51090942171709440000 * q ^ 21) -
        (2 * ((P - M) / (51090942171709440000 * q ^ 21)) - (SP - SM) / (1307674368000 * q ^ 15)) =
        (X - 2 * (P - M) + (SP - SM) * (39070080 * q ^ 6)) / (51090942171709440000 * q ^ 21) := by
      intro P M SP SM X; field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  · rw [Slo_div _ _ hq, show (x0 : ℝ) / q = (x0 * (1307674368000 * q ^ 14)) / (1307674368000 * q ^ 15) by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [Slo_div _ _ hq, show (x1 : ℝ) / q = (x1 * (1307674368000 * q ^ 14)) / (1307674368000 * q ^ 15) by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem polyOK_real (a0 ae b0 b1 x0 x1 : ℤ) (h0 : 0 ≤ a0) (he : 0 ≤ ae) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (h : polyOK a0.toNat ae.toNat b0.toNat b1.toNat x0.toNat x1.toNat = true) :
    Sup ((a0 : ℝ) / Qn) ≤ (x0 : ℝ) / Qn ∧ 2 * Sup ((a0 : ℝ) / Qn) - Slo ((ae : ℝ) / Qn) ≤ (x1 : ℝ) / Qn ∧
    (x0 : ℝ) / Qn ≤ Slo ((b0 : ℝ) / Qn) ∧ (x1 : ℝ) / Qn ≤ Slo ((b1 : ℝ) / Qn) := by
  lift a0 to ℕ using h0
  lift ae to ℕ using he
  lift b0 to ℕ using hb0
  lift b1 to ℕ using hb1
  lift x0 to ℕ using hx0
  lift x1 to ℕ using hx1
  simp only [Int.toNat_natCast] at h
  have := polyOK_nat a0 ae b0 b1 x0 x1 h
  simpa using this

/-- upper side: `sin θd ≤ x(d)` from the two checks at `θ0` (and the mirrored point `θe`). -/
theorem core_upper {θ0 θe θd x0 x1 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hθd : 0 ≤ θd) (hθd0 : θd ≤ θ0)
    (hθ0e : θ0 ≤ θe) (hθe : θe ≤ 3 / 2) (hrel : θd + t * θe = (1 + t) * θ0)
    (hu1 : Sup θ0 ≤ x0) (hu2 : 2 * Sup θ0 - Slo θe ≤ x1) :
    Real.sin θd ≤ (1 - t) * x0 + t * x1 := by
  have hpi := Real.pi_gt_three
  have hmd : θd ∈ Set.Icc 0 Real.pi := ⟨hθd, by linarith⟩
  have hme : θe ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h1t : 0 < 1 + t := by linarith
  have hne : (1 + t) ≠ 0 := h1t.ne'
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 hmd hme (show (0 : ℝ) ≤ 1 / (1 + t) by positivity)
    (show (0 : ℝ) ≤ t / (1 + t) by positivity) (by field_simp)
  simp only [smul_eq_mul] at hconc
  have hcomb : 1 / (1 + t) * θd + t / (1 + t) * θe = θ0 := by
    field_simp
    linarith
  rw [hcomb] at hconc
  have hmul : Real.sin θd + t * Real.sin θe ≤ (1 + t) * Real.sin θ0 := by
    have h := mul_le_mul_of_nonneg_left hconc h1t.le
    have e : (1 + t) * (1 / (1 + t) * Real.sin θd + t / (1 + t) * Real.sin θe) =
        Real.sin θd + t * Real.sin θe := by field_simp
    linarith
  have s0 : Real.sin θ0 ≤ Sup θ0 := sin_le_Sup (by linarith) (by linarith)
  have se : Slo θe ≤ Real.sin θe := Slo_le_sin (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_left s0 h1t.le
  have m2 := mul_le_mul_of_nonneg_left se ht0
  have m3 := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 1 - t by linarith)
  have m4 := mul_le_mul_of_nonneg_left hu2 ht0
  nlinarith

/-- lower side: `x(d) ≤ sin θd` from the two end checks (chord of the concave `sin`). -/
theorem core_lower {θ0 θ1 x0 x1 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hθ1 : 0 ≤ θ1) (h10 : θ1 ≤ θ0)
    (hθ0 : θ0 ≤ 3 / 2) (hl1 : x0 ≤ Slo θ0) (hl2 : x1 ≤ Slo θ1) :
    (1 - t) * x0 + t * x1 ≤ Real.sin ((1 - t) * θ0 + t * θ1) := by
  have hpi := Real.pi_gt_three
  have hm0 : θ0 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hm1 : θ1 ∈ Set.Icc 0 Real.pi := ⟨hθ1, by linarith⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 hm0 hm1 (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  have s0 : Slo θ0 ≤ Real.sin θ0 := Slo_le_sin (by linarith) (by linarith)
  have s1 : Slo θ1 ≤ Real.sin θ1 := Slo_le_sin hθ1 (by linarith)
  have m1 := mul_le_mul_of_nonneg_left (hl1.trans s0) (show 0 ≤ 1 - t by linarith)
  have m2 := mul_le_mul_of_nonneg_left (hl2.trans s1) ht0
  linarith

/-- the analytic check: ranges and the four polynomial inequalities; no model arithmetic -/
def anaOK (Dm st : ℕ) (Aj Thi0 Tlo0 sl : ℤ) : Bool :=
  decide (0 ≤ sl) && decide (0 ≤ 15625 * Thi0 - 2 ^ 33 - 15625 * sl * (Dm : ℤ)) &&
  decide (2 * (15625 * Thi0 - 2 ^ 33 + 15625 * sl * (Dm : ℤ)) ≤ 3 * (Qn : ℤ)) &&
  decide (0 ≤ 15625 * Tlo0 + 2 ^ 33 - 15625 * sl * (Dm : ℤ)) &&
  decide (2 * (15625 * Tlo0 + 2 ^ 33) ≤ 3 * (Qn : ℤ)) &&
  decide (0 ≤ 8192000000 * (Aj - (st : ℤ) * (Dm : ℤ))) && decide (Aj ≤ 2 ^ 23) &&
  polyOK (15625 * Thi0 - 2 ^ 33).toNat (15625 * Thi0 - 2 ^ 33 + 15625 * sl * (Dm : ℤ)).toNat
    (15625 * Tlo0 + 2 ^ 33).toNat (15625 * Tlo0 + 2 ^ 33 - 15625 * sl * (Dm : ℤ)).toNat
    (8192000000 * Aj).toNat (8192000000 * (Aj - (st : ℤ) * (Dm : ℤ))).toNat

theorem ana_sound (Dm st : ℕ) (Aj Thi0 Tlo0 sl : ℤ) (hc : anaOK Dm st Aj Thi0 Tlo0 sl = true)
    (d : ℕ) (hd : d ≤ Dm) (g : ℤ)
    (h1 : Tlo0 - sl * (d : ℤ) ≤ 524288 * (Aj - (st : ℤ) * (d : ℤ) + g))
    (h2 : 524288 * (Aj - (st : ℤ) * (d : ℤ) + g) ≤ Thi0 - sl * (d : ℤ)) :
    |((Aj - (st : ℤ) * (d : ℤ) + g : ℤ) : ℝ) / 2 ^ 23 -
      Real.arcsin (((Aj - (st : ℤ) * (d : ℤ) : ℤ) : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [anaOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hsl, ha1⟩, hae⟩, hb1⟩, hb0⟩, hx1⟩, hAj⟩, hp⟩ := hc
  have hq := Qn_pos
  have hQ := Qn_real
  have hpi := Real.pi_gt_three
  have hDz : (0 : ℤ) ≤ 15625 * sl * (Dm : ℤ) := by positivity
  have hst0z : (0 : ℤ) ≤ (st : ℤ) * (Dm : ℤ) := by positivity
  obtain ⟨u1, u2, l1, l2⟩ := polyOK_real _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) hb1
    (by linarith) hx1 hp
  have ea0 : ((15625 * Thi0 - 2 ^ 33 : ℤ) : ℝ) = 15625 * (Thi0 : ℝ) - 2 ^ 33 := by push_cast <;> ring
  have eae : ((15625 * Thi0 - 2 ^ 33 + 15625 * sl * (Dm : ℤ) : ℤ) : ℝ) =
      15625 * (Thi0 : ℝ) - 2 ^ 33 + 15625 * sl * Dm := by push_cast <;> ring
  have eb0 : ((15625 * Tlo0 + 2 ^ 33 : ℤ) : ℝ) = 15625 * (Tlo0 : ℝ) + 2 ^ 33 := by push_cast <;> ring
  have eb1 : ((15625 * Tlo0 + 2 ^ 33 - 15625 * sl * (Dm : ℤ) : ℤ) : ℝ) =
      15625 * (Tlo0 : ℝ) + 2 ^ 33 - 15625 * sl * Dm := by push_cast <;> ring
  have ex0 : ((8192000000 * Aj : ℤ) : ℝ) = 8192000000 * (Aj : ℝ) := by push_cast <;> ring
  have ex1 : ((8192000000 * (Aj - (st : ℤ) * (Dm : ℤ)) : ℤ) : ℝ) = 8192000000 * ((Aj : ℝ) - st * Dm) := by
    push_cast <;> ring
  rw [ea0, ex0] at u1
  rw [ea0, eae, ex1] at u2
  rw [ex0, eb0] at l1
  rw [ex1, eb1] at l2
  -- real versions of the integer facts
  have hslR : (0 : ℝ) ≤ (sl : ℝ) := by exact_mod_cast hsl
  have ha1R : (0 : ℝ) ≤ 15625 * (Thi0 : ℝ) - 2 ^ 33 - 15625 * sl * Dm := by exact_mod_cast ha1
  have haeR : 2 * (15625 * (Thi0 : ℝ) - 2 ^ 33 + 15625 * sl * Dm) ≤ 3 * (Qn : ℝ) := by exact_mod_cast hae
  have hb1R : (0 : ℝ) ≤ 15625 * (Tlo0 : ℝ) + 2 ^ 33 - 15625 * sl * Dm := by exact_mod_cast hb1
  have hb0R : 2 * (15625 * (Tlo0 : ℝ) + 2 ^ 33) ≤ 3 * (Qn : ℝ) := by exact_mod_cast hb0
  have hx1R : (0 : ℝ) ≤ 8192000000 * ((Aj : ℝ) - st * Dm) := by exact_mod_cast hx1
  have hAjR : (Aj : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hAj
  have h1R : (Tlo0 : ℝ) - sl * d ≤ 524288 * ((Aj : ℝ) - st * d + g) := by exact_mod_cast h1
  have h2R : 524288 * ((Aj : ℝ) - st * d + g) ≤ (Thi0 : ℝ) - sl * d := by exact_mod_cast h2
  have hdR : (d : ℝ) ≤ Dm := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hDm0 : (0 : ℝ) ≤ Dm := by positivity
  have hst0 : (0 : ℝ) ≤ st := by positivity
  have hstd : (st : ℝ) * d ≤ st * Dm := mul_le_mul_of_nonneg_left hdR hst0
  have hstd0 : 0 ≤ (st : ℝ) * d := by positivity
  have hsld : (sl : ℝ) * d ≤ sl * Dm := mul_le_mul_of_nonneg_left hdR hslR
  have hsld0 : 0 ≤ (sl : ℝ) * d := by positivity
  have hslD0 : 0 ≤ (sl : ℝ) * Dm := by positivity
  -- t = d / Dm
  obtain ⟨t, ht0, ht1, htD⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (d : ℝ) = t * Dm := by
    by_cases h0 : Dm = 0
    · subst h0
      have : d = 0 := by omega
      subst this
      exact ⟨0, le_refl _, by norm_num, by simp⟩
    · have hDp : (0 : ℝ) < Dm := by exact_mod_cast Nat.pos_of_ne_zero h0
      refine ⟨(d : ℝ) / Dm, by positivity, ?_, ?_⟩
      · rw [div_le_one hDp]; exact hdR
      · field_simp
  generalize ((Qn : ℕ) : ℝ) = q at *
  have hxI : (((Aj - (st : ℤ) * (d : ℤ) : ℤ) : ℝ) / 2 ^ 23) ∈ Set.Icc (-1 : ℝ) 1 := by
    push_cast
    constructor
    · have : (0 : ℝ) ≤ ((Aj : ℝ) - st * d) / 2 ^ 23 := div_nonneg (by linarith) (by positivity)
      linarith
    · rw [div_le_one (by positivity)]; linarith
  have xd_eq : (((Aj - (st : ℤ) * (d : ℤ) : ℤ) : ℝ) / 2 ^ 23) =
      (1 - t) * (8192000000 * (Aj : ℝ) / q) + t * (8192000000 * ((Aj : ℝ) - st * Dm) / q) := by
    push_cast
    rw [hQ, htD]
    ring
  rw [abs_le]
  constructor
  · -- arcsin x ≤ θL(d) ≤ (A + g)/2^23 + ε
    have low := core_lower (θ0 := (15625 * (Tlo0 : ℝ) + 2 ^ 33) / q)
      (θ1 := (15625 * (Tlo0 : ℝ) + 2 ^ 33 - 15625 * sl * Dm) / q) ht0 ht1
      (div_nonneg hb1R hq.le) (div_le_div_of_nonneg_right (by linarith) hq.le)
      (by rw [div_le_iff₀ hq]; linarith) l1 l2
    have hθ : (1 - t) * ((15625 * (Tlo0 : ℝ) + 2 ^ 33) / q) + t * ((15625 * (Tlo0 : ℝ) + 2 ^ 33 - 15625 * sl * Dm) / q) =
        (15625 * ((Tlo0 : ℝ) - sl * d) + 2 ^ 33) / q := by
      rw [htD]; ring
    rw [hθ, ← xd_eq] at low
    have hθ0 : 0 ≤ (15625 * ((Tlo0 : ℝ) - sl * d) + 2 ^ 33) / q := div_nonneg (by linarith) hq.le
    have hθ1 : (15625 * ((Tlo0 : ℝ) - sl * d) + 2 ^ 33) / q ≤ 3 / 2 := by
      rw [div_le_iff₀ hq]; linarith
    have harc := (Real.arcsin_le_iff_le_sin hxI ⟨by linarith, by linarith⟩).2 low
    have hm : (15625 * ((Tlo0 : ℝ) - sl * d) + 2 ^ 33) / q ≤
        ((Aj - (st : ℤ) * (d : ℤ) + g : ℤ) : ℝ) / 2 ^ 23 + 1 / 8000000 := by
      have e : ((Aj - (st : ℤ) * (d : ℤ) + g : ℤ) : ℝ) / 2 ^ 23 + 1 / 8000000 =
          (8192000000 * ((Aj : ℝ) - st * d + g) + 2 ^ 33) / q := by
        push_cast; rw [hQ]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hq.le
    linarith
  · -- (A + g)/2^23 − ε ≤ θH(d) ≤ arcsin x
    have hrel : (15625 * ((Thi0 : ℝ) - sl * d) - 2 ^ 33) / q + t * ((15625 * (Thi0 : ℝ) - 2 ^ 33 + 15625 * sl * Dm) / q) =
        (1 + t) * ((15625 * (Thi0 : ℝ) - 2 ^ 33) / q) := by
      rw [htD]; ring
    have up := core_upper (θ0 := (15625 * (Thi0 : ℝ) - 2 ^ 33) / q)
      (θe := (15625 * (Thi0 : ℝ) - 2 ^ 33 + 15625 * sl * Dm) / q)
      (θd := (15625 * ((Thi0 : ℝ) - sl * d) - 2 ^ 33) / q) ht0 ht1
      (div_nonneg (by linarith) hq.le) (div_le_div_of_nonneg_right (by linarith) hq.le)
      (div_le_div_of_nonneg_right (by linarith) hq.le) (by rw [div_le_iff₀ hq]; linarith) hrel u1 u2
    rw [← xd_eq] at up
    have hθ0 : 0 ≤ (15625 * ((Thi0 : ℝ) - sl * d) - 2 ^ 33) / q := div_nonneg (by linarith) hq.le
    have hθ1 : (15625 * ((Thi0 : ℝ) - sl * d) - 2 ^ 33) / q ≤ 3 / 2 := by
      rw [div_le_iff₀ hq]; linarith
    have harc := (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ hxI).2 up
    have hm : ((Aj - (st : ℤ) * (d : ℤ) + g : ℤ) : ℝ) / 2 ^ 23 - 1 / 8000000 ≤
        (15625 * ((Thi0 : ℝ) - sl * d) - 2 ^ 33) / q := by
      have e : ((Aj - (st : ℤ) * (d : ℤ) + g : ℤ) : ℝ) / 2 ^ 23 - 1 / 8000000 =
          (8192000000 * ((Aj : ℝ) - st * d + g) - 2 ^ 33) / q := by
        push_cast; rw [hQ]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hq.le
    linarith

end LP2Spec.M40.CG
