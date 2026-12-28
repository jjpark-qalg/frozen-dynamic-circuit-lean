/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proved real-analysis lemmas used by the non-vacuity evidence.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Check
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open QuantumComputation.Specs LP2Spec.M40

namespace LP2Spec.M40.Ev

/-- `θ ≤ arcsin (Y / 2^23)` certificate for `θ = A / D`, via
`sin θ ≤ (5-term series)`; used here only for the non-vacuity evidence (the spec's `posCheck` uses the
longer `lowS`). -/
def lowN (Y A : ℕ) : Bool :=
  2 ^ 23 * (72 * Dn ^ 2 * (5040 * A * Dn ^ 6 + 42 * A ^ 5 * Dn ^ 2) + A ^ 9) ≤
    Y * 362880 * Dn ^ 9 + 2 ^ 23 * (72 * Dn ^ 2 * (840 * A ^ 3 * Dn ^ 4 + A ^ 7))

/-- Alternating-series bounds for `sin` on `[0, 2]`. -/
theorem sin_bounds {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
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
  have hlo := hanti.alternating_series_le_tendsto htend 2
  have hhi := hanti.tendsto_le_alternating_series htend 2
  norm_num [hf, Finset.sum_range_succ, Nat.factorial] at hlo hhi
  constructor <;> linarith

theorem Dn_pos : (0 : ℝ) < (Dn : ℝ) := by unfold Dn; positivity

theorem Dn_real : (Dn : ℝ) = 2 ^ 23 * 8000000 := by unfold Dn; push_cast; ring

theorem pi_half_gt : (3 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]

theorem low_sound (Y A : ℕ) (h : lowN Y A = true) (hA : 2 * A ≤ 3 * Dn) :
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
  have hs := (sin_bounds h0 (by linarith)).2
  simp only [lowN, decide_eq_true_eq] at h
  have hR : ((2 ^ 23 * (72 * Dn ^ 2 * (5040 * A * Dn ^ 6 + 42 * A ^ 5 * Dn ^ 2) + A ^ 9) : ℕ) : ℝ)
      ≤ ((Y * 362880 * Dn ^ 9 + 2 ^ 23 * (72 * Dn ^ 2 * (840 * A ^ 3 * Dn ^ 4 + A ^ 7)) : ℕ) : ℝ) :=
    by exact_mod_cast h
  push_cast at hR
  rw [← hd_def] at hR
  have hid : θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 + θ ^ 9 / 362880 =
      (362880 * A * d ^ 8 - 60480 * A ^ 3 * d ^ 6 + 3024 * A ^ 5 * d ^ 4 - 72 * A ^ 7 * d ^ 2 +
        A ^ 9) / (362880 * d ^ 9) := by
    rw [hθ]; field_simp; ring
  have hfin : (362880 * A * d ^ 8 - 60480 * A ^ 3 * d ^ 6 + 3024 * A ^ 5 * d ^ 4 -
      72 * A ^ 7 * d ^ 2 + A ^ 9) / (362880 * d ^ 9) ≤ (Y : ℝ) / 2 ^ 23 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hR]
  linarith

/-! ## Fixed-point decoding at k = 25 -/

theorem twosCompInt_25 (u : Fin (2 ^ 25)) :
    twosCompInt u = if u.val < 2 ^ 24 then (u.val : ℤ) else (u.val : ℤ) - 2 ^ 25 := by
  rw [twosCompInt, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofFin]
  by_cases h : u.val < 2 ^ 24
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]; push_cast; rfl

theorem twosCompFixed_25 (u : Fin (2 ^ 25)) :
    twosCompFixed u = (twosCompInt u : ℝ) / 2 ^ 23 := by
  rw [twosCompFixed]

theorem eps_eq : (1.25e-7 : ℝ) = 1 / 8000000 := by norm_num

end LP2Spec.M40.Ev
