/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Analytic part of the block argument (no model arithmetic here). For a block of 64 magnitudes `A = Aj
− d` (d = 0..63) with model output `A + g`, `16 g ≤ H + L ≤ 16 g + 15`, `−455 ≤ 256 L + 23 d ≤ 368`,
the accuracy follows from four polynomial inequalities at the block ends:
- `arcsin x ≥ θH(d)` for all d: `sin ≤ P5`, `P5` concave (tangent at d = 0), so 2 end checks
  (`tanChk`)
- `arcsin x ≤ θL(d)` for all d: `sin` concave on `[0, π]` (chord), `P7 ≤ sin`, so 2 end checks
  (`p7Chk`) θ = n / Q with Q = 2^35 · 15625, both θH and θL affine in d.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Near1
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs

namespace LP2Spec.M40.C

def Qd : ℤ := 536870912000000

theorem Qd_real : ((Qd : ℤ) : ℝ) = 536870912000000 := by unfold Qd; push_cast; ring

/-- tangent check: `P5(n0/Q) + P5'(n0/Q) (n1/Q − n0/Q) ≤ m/Q` -/
def tanChk (n0 n1 m : ℤ) : Bool :=
  decide (120 * Qd ^ 4 * n0 - 20 * Qd ^ 2 * n0 ^ 3 + n0 ^ 5 + 5 * (24 * Qd ^ 4 - 12 * Qd ^ 2 * n0 ^ 2 + n0 ^ 4) * (n1 - n0)
    ≤ 120 * Qd ^ 4 * m)

/-- P7 check: `m/Q ≤ P7(n/Q)` -/
def p7Chk (n m : ℤ) : Bool :=
  decide (5040 * Qd ^ 6 * m ≤ 5040 * Qd ^ 6 * n - 840 * Qd ^ 4 * n ^ 3 + 42 * Qd ^ 2 * n ^ 5 - n ^ 7)

noncomputable def P5 (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120
noncomputable def P5d (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24
noncomputable def P7 (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040

theorem p5_tangent {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    P5 b ≤ P5 a + P5d a * (b - a) := by
  have key : P5 b - P5 a - P5d a * (b - a) =
      (b - a) ^ 2 * (-(2 * a + b) / 6 + (b ^ 3 + 2 * a * b ^ 2 + 3 * a ^ 2 * b + 4 * a ^ 3) / 120) := by
    unfold P5 P5d; ring
  have h1 : b ^ 3 ≤ b := by nlinarith [mul_nonneg hb0 hb0, mul_le_mul_of_nonneg_left hb1 (mul_nonneg hb0 hb0)]
  have h2 : a * b ^ 2 ≤ a := by nlinarith [mul_nonneg ha0 hb0, mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha0 hb0)]
  have h3 : a ^ 2 * b ≤ a := by nlinarith [mul_nonneg ha0 hb0, mul_le_mul_of_nonneg_left ha1 (mul_nonneg ha0 hb0)]
  have h4 : a ^ 3 ≤ a := by nlinarith [mul_nonneg ha0 ha0, mul_le_mul_of_nonneg_left ha1 (mul_nonneg ha0 ha0)]
  have hbr : -(2 * a + b) / 6 + (b ^ 3 + 2 * a * b ^ 2 + 3 * a ^ 2 * b + 4 * a ^ 3) / 120 ≤ 0 := by
    linarith
  have : (b - a) ^ 2 * (-(2 * a + b) / 6 + (b ^ 3 + 2 * a * b ^ 2 + 3 * a ^ 2 * b + 4 * a ^ 3) / 120) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hbr
  linarith

theorem sin_le_P5 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.sin t ≤ P5 t := by
  have hs := (Pf.sin_bounds7 h0 (by linarith)).2
  have t2 : t ^ 2 ≤ 1 := by nlinarith
  have e7 : 0 ≤ t ^ 7 := by positivity
  have e11 : 0 ≤ t ^ 11 := by positivity
  have a1 : t ^ 9 ≤ t ^ 7 := by
    have : t ^ 9 = t ^ 7 * t ^ 2 := by ring
    rw [this]; nlinarith
  have a2 : t ^ 13 ≤ t ^ 11 := by
    have : t ^ 13 = t ^ 11 * t ^ 2 := by ring
    rw [this]; nlinarith
  unfold P5
  linarith

theorem P7_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : P7 t ≤ Real.sin t := by
  have hs := (Pf.sin_bounds7 h0 (by linarith)).1
  have e9 : 0 ≤ t ^ 9 := by positivity
  have t2 : t ^ 2 ≤ 1 := by nlinarith
  have a1 : t ^ 11 ≤ t ^ 9 := by
    have : t ^ 11 = t ^ 9 * t ^ 2 := by ring
    rw [this]; nlinarith
  unfold P7
  linarith

theorem tanChk_real (n0 n1 m : ℤ) (h : tanChk n0 n1 m = true) :
    P5 ((n0 : ℝ) / 536870912000000) + P5d ((n0 : ℝ) / 536870912000000) *
      ((n1 : ℝ) / 536870912000000 - (n0 : ℝ) / 536870912000000) ≤ (m : ℝ) / 536870912000000 := by
  simp only [tanChk, decide_eq_true_eq] at h
  have hR : ((120 * Qd ^ 4 * n0 - 20 * Qd ^ 2 * n0 ^ 3 + n0 ^ 5 + 5 * (24 * Qd ^ 4 - 12 * Qd ^ 2 * n0 ^ 2 + n0 ^ 4) * (n1 - n0) : ℤ) : ℝ)
      ≤ ((120 * Qd ^ 4 * m : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hR
  rw [Qd_real] at hR
  unfold P5 P5d
  rw [← sub_nonneg]
  have e : (m : ℝ) / 536870912000000 - (n0 / 536870912000000 - (n0 / 536870912000000) ^ 3 / 6 + (n0 / 536870912000000) ^ 5 / 120 +
      (1 - (n0 / 536870912000000) ^ 2 / 2 + (n0 / 536870912000000) ^ 4 / 24) * (n1 / 536870912000000 - n0 / 536870912000000)) =
      (120 * 536870912000000 ^ 4 * m - (120 * 536870912000000 ^ 4 * n0 - 20 * 536870912000000 ^ 2 * n0 ^ 3 + n0 ^ 5 +
        5 * (24 * 536870912000000 ^ 4 - 12 * 536870912000000 ^ 2 * n0 ^ 2 + n0 ^ 4) * (n1 - n0))) / (120 * 536870912000000 ^ 5) := by
    field_simp; ring
  rw [e]
  apply div_nonneg _ (by positivity)
  linarith

theorem p7Chk_real (n m : ℤ) (h : p7Chk n m = true) :
    (m : ℝ) / 536870912000000 ≤ P7 ((n : ℝ) / 536870912000000) := by
  simp only [p7Chk, decide_eq_true_eq] at h
  have hR : ((5040 * Qd ^ 6 * m : ℤ) : ℝ) ≤ ((5040 * Qd ^ 6 * n - 840 * Qd ^ 4 * n ^ 3 + 42 * Qd ^ 2 * n ^ 5 - n ^ 7 : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  rw [Qd_real] at hR
  unfold P7
  rw [← sub_nonneg]
  have e : n / 536870912000000 - (n / 536870912000000) ^ 3 / 6 + (n / 536870912000000) ^ 5 / 120 - (n / 536870912000000) ^ 7 / 5040
      - (m : ℝ) / 536870912000000 =
      ((5040 * 536870912000000 ^ 6 * n - 840 * 536870912000000 ^ 4 * n ^ 3 + 42 * 536870912000000 ^ 2 * n ^ 5 - n ^ 7)
        - 5040 * 536870912000000 ^ 6 * m) / (5040 * 536870912000000 ^ 7) := by
    field_simp; ring
  rw [e]
  apply div_nonneg _ (by positivity)
  linarith

/-- block endpoints (θ numerators over Q, x numerator) -/
def nH (Aj H d : ℤ) : ℤ := 15625 * (4096 * (Aj - d) + 256 * H + 368 - 23 * d) - 2 ^ 26
def nL (Aj H d : ℤ) : ℤ := 15625 * (4096 * (Aj - d) + 256 * (H - 15) - 455 - 23 * d) + 2 ^ 26
def mX (Aj d : ℤ) : ℤ := 64000000 * (Aj - d)

/-- the analytic block check (4 polynomial inequalities and ranges); no model arithmetic -/
def blkOK (Aj H : ℤ) : Bool :=
  decide (63 ≤ Aj) && decide (Aj ≤ 2 ^ 23) &&
  decide (0 ≤ nH Aj H 63) && decide (nH Aj H 0 ≤ Qd) && decide (0 ≤ nL Aj H 63) && decide (nL Aj H 0 ≤ Qd) &&
  tanChk (nH Aj H 0) (nH Aj H 0) (mX Aj 0) && tanChk (nH Aj H 0) (nH Aj H 63) (mX Aj 63) &&
  p7Chk (nL Aj H 0) (mX Aj 0) && p7Chk (nL Aj H 63) (mX Aj 63)

theorem block_sound (Aj H : ℤ) (hc : blkOK Aj H = true) (d : ℕ) (hd : d < 64) (g L : ℤ)
    (hg1 : 16 * g ≤ H + L) (hg2 : H + L ≤ 16 * g + 15)
    (hL1 : -455 ≤ 256 * L + 23 * (d : ℤ)) (hL2 : 256 * L + 23 * (d : ℤ) ≤ 368) :
    |((Aj - d + g : ℤ) : ℝ) / 2 ^ 23 - Real.arcsin (((Aj - d : ℤ) : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  simp only [blkOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, c1⟩, c2⟩, c3⟩, c4⟩ := hc
  have hQ := Qd_real
  have hpi := Real.pi_gt_three
  -- reals
  set q : ℝ := 536870912000000 with hq
  set t : ℝ := (d : ℝ) / 63 with ht
  have hd' : (d : ℝ) ≤ 63 := by exact_mod_cast (show d ≤ 63 by omega)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by norm_num)]; exact hd'
  have x_eq : (((Aj - d : ℤ) : ℝ) / 2 ^ 23) = (mX Aj d : ℝ) / q := by
    unfold mX; push_cast; rw [hq]; field_simp; ring
  have mlin : (mX Aj d : ℝ) / q = (1 - t) * ((mX Aj 0 : ℝ) / q) + t * ((mX Aj 63 : ℝ) / q) := by
    unfold mX; push_cast; rw [ht]; field_simp; ring
  have hx0 : 0 ≤ (((Aj - d : ℤ) : ℝ) / 2 ^ 23) := by
    apply div_nonneg _ (by positivity); push_cast
    have : (63 : ℝ) ≤ Aj := by exact_mod_cast hA1
    linarith
  have hx1 : (((Aj - d : ℤ) : ℝ) / 2 ^ 23) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast
    have : (Aj : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hA2
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  have hxI : (((Aj - d : ℤ) : ℝ) / 2 ^ 23) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
  -- θ numerators as reals
  have nHlin : ∀ e : ℤ, (nH Aj H e : ℝ) = nH Aj H 0 - 64359375 * e := by
    intro e; unfold nH; push_cast; ring
  have nLlin : ∀ e : ℤ, (nL Aj H e : ℝ) = nL Aj H 0 - 64359375 * e := by
    intro e; unfold nL; push_cast; ring
  have r1 : (0 : ℝ) ≤ nH Aj H 63 := by exact_mod_cast hr1
  have r2 : (nH Aj H 0 : ℝ) ≤ q := by
    have := (show ((nH Aj H 0 : ℤ) : ℝ) ≤ ((Qd : ℤ) : ℝ) by exact_mod_cast hr2); rw [hQ] at this; exact this
  have r3 : (0 : ℝ) ≤ nL Aj H 63 := by exact_mod_cast hr3
  have r4 : (nL Aj H 0 : ℝ) ≤ q := by
    have := (show ((nL Aj H 0 : ℤ) : ℝ) ≤ ((Qd : ℤ) : ℝ) by exact_mod_cast hr4); rw [hQ] at this; exact this
  have n63H := nHlin 63
  have n63L := nLlin 63
  have ndH := nHlin d
  have ndL := nLlin d
  push_cast at n63H n63L ndH ndL
  have hdR : (0 : ℝ) ≤ d := by positivity
  rw [abs_le]
  constructor
  · -- lower: arcsin x ≤ θL(d) ≤ (A + g)/2^23 + ε
    set θ : ℝ := (nL Aj H d : ℝ) / q with hθ
    have hθ0 : 0 ≤ θ := by rw [hθ]; apply div_nonneg _ (by positivity); rw [ndL]; nlinarith
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; rw [ndL]; nlinarith
    have p0 : 0 ≤ (nL Aj H 0 : ℝ) / q := by apply div_nonneg _ (by positivity); nlinarith
    have p0' : (nL Aj H 0 : ℝ) / q ≤ 1 := by rw [div_le_one (by positivity)]; exact r4
    have p1 : 0 ≤ (nL Aj H 63 : ℝ) / q := by apply div_nonneg r3 (by positivity)
    have p1' : (nL Aj H 63 : ℝ) / q ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have s0 := (p7Chk_real _ _ c3).trans (P7_le_sin p0 p0')
    have s1 := (p7Chk_real _ _ c4).trans (P7_le_sin p1 p1')
    rw [← hq] at s0 s1
    have hm0 : (nL Aj H 0 : ℝ) / q ∈ Set.Icc 0 Real.pi := ⟨p0, by linarith⟩
    have hm1 : (nL Aj H 63 : ℝ) / q ∈ Set.Icc 0 Real.pi := ⟨p1, by linarith⟩
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 hm0 hm1 (show (0 : ℝ) ≤ 1 - t by linarith) ht0
      (by ring)
    simp only [smul_eq_mul] at hconc
    have hcomb : (1 - t) * ((nL Aj H 0 : ℝ) / q) + t * ((nL Aj H 63 : ℝ) / q) = θ := by
      rw [hθ, ndL, n63L, ht]; field_simp; ring
    rw [hcomb] at hconc
    have hsin : (((Aj - d : ℤ) : ℝ) / 2 ^ 23) ≤ Real.sin θ := by
      rw [x_eq, mlin]
      nlinarith [mul_le_mul_of_nonneg_left s0 (show 0 ≤ 1 - t by linarith), mul_le_mul_of_nonneg_left s1 ht0]
    have harc : Real.arcsin (((Aj - d : ℤ) : ℝ) / 2 ^ 23) ≤ θ :=
      (Real.arcsin_le_iff_le_sin hxI ⟨by linarith, by linarith⟩).2 hsin
    have hint : (nL Aj H d : ℝ) ≤ 64000000 * ((Aj - d + g : ℤ) : ℝ) + 2 ^ 26 := by
      have : nL Aj H d ≤ 64000000 * (Aj - d + g) + 2 ^ 26 := by unfold nL; omega
      exact_mod_cast this
    have : θ ≤ ((Aj - d + g : ℤ) : ℝ) / 2 ^ 23 + 1 / 8000000 := by
      rw [hθ, div_le_iff₀ (by positivity)]
      have e : (((Aj - d + g : ℤ) : ℝ) / 2 ^ 23 + 1 / 8000000) * q = 64000000 * ((Aj - d + g : ℤ) : ℝ) + 2 ^ 26 := by
        rw [hq]; field_simp; ring
      rw [e]; exact hint
    linarith
  · -- upper: (A + g)/2^23 − ε ≤ θH(d) ≤ arcsin x
    set θ : ℝ := (nH Aj H d : ℝ) / q with hθ
    set a : ℝ := (nH Aj H 0 : ℝ) / q with ha
    set b : ℝ := (nH Aj H 63 : ℝ) / q with hb
    have hθ0 : 0 ≤ θ := by rw [hθ]; apply div_nonneg _ (by positivity); rw [ndH]; nlinarith
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; rw [ndH]; nlinarith
    have ha0 : 0 ≤ a := by rw [ha]; apply div_nonneg _ (by positivity); nlinarith
    have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; exact r2
    have k0 := tanChk_real _ _ _ c1
    have k1 := tanChk_real _ _ _ c2
    rw [← hq, ← ha] at k0 k1
    rw [← hb] at k1
    have hθa : θ - a = t * (b - a) := by rw [hθ, ha, hb, ndH, n63H, ht]; field_simp; ring
    have tang := p5_tangent ha0 ha1 hθ0 hθ1
    have hsin : Real.sin θ ≤ (((Aj - d : ℤ) : ℝ) / 2 ^ 23) := by
      have s := sin_le_P5 hθ0 hθ1
      rw [x_eq, mlin]
      simp only [sub_self, mul_zero, add_zero] at k0
      have hc := add_le_add (mul_le_mul_of_nonneg_left k0 (show 0 ≤ 1 - t by linarith))
        (mul_le_mul_of_nonneg_left k1 ht0)
      calc Real.sin θ ≤ P5 θ := s
        _ ≤ P5 a + P5d a * (θ - a) := tang
        _ = (1 - t) * P5 a + t * (P5 a + P5d a * (b - a)) := by rw [hθa]; ring
        _ ≤ _ := hc
    have harc : θ ≤ Real.arcsin (((Aj - d : ℤ) : ℝ) / 2 ^ 23) :=
      (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ hxI).2 hsin
    have hint : 64000000 * ((Aj - d + g : ℤ) : ℝ) - 2 ^ 26 ≤ (nH Aj H d : ℝ) := by
      have : 64000000 * (Aj - d + g) - 2 ^ 26 ≤ nH Aj H d := by unfold nH; omega
      exact_mod_cast this
    have : ((Aj - d + g : ℤ) : ℝ) / 2 ^ 23 - 1 / 8000000 ≤ θ := by
      rw [hθ, le_div_iff₀ (by positivity)]
      have e : (((Aj - d + g : ℤ) : ℝ) / 2 ^ 23 - 1 / 8000000) * q = 64000000 * ((Aj - d + g : ℤ) : ℝ) - 2 ^ 26 := by
        rw [hq]; field_simp; ring
      rw [e]; exact hint
    linarith

end LP2Spec.M40.C
