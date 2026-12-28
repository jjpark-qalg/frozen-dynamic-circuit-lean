/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

From the block checks to `AccurateOn 851969 917504` (symbolic in the input).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2C.Blocks
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs

namespace LP2Spec.M40.C

open LP2Spec.M40.Pf LP2Spec.M40.Ev

/-- model output and accuracy of one magnitude `A` of cell 334 (from its block check). -/
theorem mag_ok (A : ℕ) (h1 : 851969 ≤ A) (h2 : A ≤ 917504) :
    ∃ g : ℤ, 0 ≤ g ∧ g ≤ 100000 ∧ zMag A = A + g ∧
      |((A + g : ℤ) : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
  set u := 917504 - A with hu
  set j := u / 64 with hj
  set d := u % 64 with hd
  have hj1 : j < 1024 := by omega
  have hd1 : d < 64 := Nat.mod_lt _ (by norm_num)
  have hb := blk334_all j hj1
  simp only [blk334, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hM1, hM2⟩, hH1⟩, hH2⟩, hc⟩ := hb
  have hU : 2 ^ 23 - A = 7471104 + 64 * j + d := by omega
  have hz : zMag A = (A : ℤ) + Int.fdiv (Hb j + lowL d) 16 := by
    unfold zMag
    rw [if_neg (by omega), hU, gOut_block j d hj1 hd1 hM1 hM2]
  set g := Int.fdiv (Hb j + lowL d) 16 with hg
  have hg' : g = (Hb j + lowL d) / 16 := Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)
  have hL := lowL_bounds d hd1
  have hg1 : 16 * g ≤ Hb j + lowL d := by omega
  have hg2 : Hb j + lowL d ≤ 16 * g + 15 := by omega
  have hs := block_sound (917504 - 64 * (j : ℤ)) (Hb j) hc d hd1 g (lowL d) hg1 hg2 hL.1 hL.2
  have hA : (917504 - 64 * (j : ℤ) - (d : ℤ)) = (A : ℤ) := by omega
  rw [hA] at hs
  refine ⟨g, by omega, by omega, hz, ?_⟩
  push_cast at hs ⊢
  exact hs

/-- `AccurateOn A A` from the accuracy of `zMag A` (sign-magnitude, as `posCheckN_sound`). -/
theorem acc_of_mag (A : ℕ) (h1 : 1 ≤ A) (h2 : A ≤ 2 ^ 23) (g : ℤ) (hg0 : 0 ≤ g) (hg1 : g ≤ 100000)
    (hz : zMag A = A + g)
    (herr : |((A + g : ℤ) : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000) :
    ∀ y : Fin (2 ^ 25), (A : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ A →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  intro y hl hh
  have hA : |twosCompInt y| = A := le_antisymm hh hl
  have hq : z40 A = (A : ℕ) + g.toNat := by
    rw [z40_pos (by omega), hz]
    have : ((A : ℤ) + g) % 2 ^ 25 = (A : ℤ) + g := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]; omega
  have hqR : ((z40 A : ℕ) : ℝ) = ((A + g : ℤ) : ℝ) := by
    rw [hq]; push_cast; congr 1; exact_mod_cast Int.toNat_of_nonneg hg0
  have hq1 : 1 ≤ z40 A := by rw [hq]; omega
  have hqlt : z40 A < 2 ^ 24 := by rw [hq]; omega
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
    rw [hzv, if_pos hqlt, hyA]
    push_cast
    rw [hqR]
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
      abs_neg, hqR]
    exact herr

theorem cell334 : AccurateOn 851969 917504 := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  obtain ⟨g, hg0, hg1, hz, herr⟩ := mag_ok A (by exact_mod_cast hl) (by exact_mod_cast hh)
  exact acc_of_mag A (by omega) (by omega) g hg0 hg1 hz herr y (by rw [hA]) (by rw [hA])

end LP2Spec.M40.C
