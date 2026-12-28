/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import QuantumComputationSpecs.A5MSpec.Prelude
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rounding-table theorem

Table: `z y = round (arcsin (twosCompFixed y) * 2^(k-2))`, encoded as a `k`-bit two's complement
value. The rounded value lies in `[-2^(k-1), 2^(k-1))` because `π < 3.15 < 4 - 2^(2-k)` for
`k ≥ 3`, and the rounding error is at most `1/2` ulp `= 1 / 2^(k-1)`.
-/

@[expose] public section

namespace QuantumComputation.Specs.G1Disp

/-- Rounded scaled arcsine of the decoded input. -/
noncomputable def roundTableInt (k : ℕ) (y : Fin (2 ^ k)) : ℤ :=
  round (Real.arcsin (twosCompFixed y) * (2 : ℝ) ^ (k - 2))

/-- The rounding table, encoded as `k`-bit two's complement. -/
noncomputable def roundTable (k : ℕ) (y : Fin (2 ^ k)) : Fin (2 ^ k) :=
  (BitVec.ofInt k (roundTableInt k y)).toFin

theorem roundTableInt_bounds (j : ℕ) (y : Fin (2 ^ (j + 3))) :
    -(2 : ℤ) ^ (j + 2) ≤ roundTableInt (j + 3) y ∧ roundTableInt (j + 3) y < (2 : ℤ) ^ (j + 2) := by
  set t : ℝ := Real.arcsin (twosCompFixed y) * (2 : ℝ) ^ (j + 3 - 2) with ht
  have hr := abs_sub_round t
  have hlo := Real.neg_pi_div_two_le_arcsin (twosCompFixed y)
  have hhi := Real.arcsin_le_pi_div_two (twosCompFixed y)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hpow : (2 : ℝ) ^ (j + 3 - 2) = 2 * (2 : ℝ) ^ j := by
    rw [show j + 3 - 2 = j + 1 by omega, pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by
    rw [pow_add]; norm_num; ring
  have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have htlo : -(Real.pi * (2 : ℝ) ^ j) ≤ t := by
    rw [ht, hpow]; nlinarith
  have hthi : t ≤ Real.pi * (2 : ℝ) ^ j := by
    rw [ht, hpow]; nlinarith
  rw [abs_le] at hr
  have hm : roundTableInt (j + 3) y = round t := rfl
  rw [hm]
  constructor
  · have : (-(2 : ℝ) ^ (j + 2)) ≤ (round t : ℝ) := by
      rw [hpow2]; norm_num at hpi; nlinarith
    exact_mod_cast this
  · have : (round t : ℝ) < (2 : ℝ) ^ (j + 2) := by
      rw [hpow2]; norm_num at hpi; nlinarith
    exact_mod_cast this

theorem twosCompInt_roundTable (j : ℕ) (y : Fin (2 ^ (j + 3))) :
    twosCompInt (roundTable (j + 3) y) = roundTableInt (j + 3) y := by
  obtain ⟨h1, h2⟩ := roundTableInt_bounds j y
  simp only [twosCompInt, roundTable, BitVec.ofFin_toFin]
  exact BitVec.toInt_ofInt_eq_self (by omega) (by simpa using h1) (by simpa using h2)

theorem arcsin_round_table (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 1 / (2 : ℝ) ^ (k - 1) ≤ ε) :
    ∃ z : Fin (2 ^ k) → Fin (2 ^ k),
      ∀ y ∈ arcsinValidInputs k, SatisfiesArcsinAbsError ε y (z y) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  refine ⟨roundTable (j + 3), fun y _ ↦ ?_⟩
  unfold SatisfiesArcsinAbsError
  refine le_trans ?_ hε
  rw [twosCompFixed, twosCompInt_roundTable]
  set a := Real.arcsin (twosCompFixed y)
  have hs : (0 : ℝ) < (2 : ℝ) ^ (j + 3 - 2) := by positivity
  have hr := abs_sub_round (a * (2 : ℝ) ^ (j + 3 - 2))
  have hm : (roundTableInt (j + 3) y : ℝ) = (round (a * (2 : ℝ) ^ (j + 3 - 2)) : ℝ) := rfl
  have heq : (roundTableInt (j + 3) y : ℝ) / (2 : ℝ) ^ (j + 3 - 2) - a =
      -((a * (2 : ℝ) ^ (j + 3 - 2) - round (a * (2 : ℝ) ^ (j + 3 - 2))) /
        (2 : ℝ) ^ (j + 3 - 2)) := by
    rw [hm]; field_simp; ring
  rw [heq, abs_neg, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h2 : (2 : ℝ) ^ (j + 3 - 1) = 2 * (2 : ℝ) ^ (j + 3 - 2) := by
    rw [show j + 3 - 1 = (j + 3 - 2) + 1 by omega, pow_succ]; ring
  rw [h2]
  calc |a * (2 : ℝ) ^ (j + 3 - 2) - round (a * (2 : ℝ) ^ (j + 3 - 2))| ≤ 1 / 2 := hr
    _ = 1 / (2 * (2 : ℝ) ^ (j + 3 - 2)) * (2 : ℝ) ^ (j + 3 - 2) := by field_simp

end QuantumComputation.Specs.G1Disp
