/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model structure of a block for a generic cell, and the glue to the `AccurateOn`. Proof-side file
(not part of any statement). Generalizes LP2C `Cell334.lean` / `Glue.lean`: cell constants (C0full,
−C1, C2), window source bits, window shift `S = 2^s` and fixed low window bits `κ` are arguments. No
model point is evaluated here: every lemma is symbolic in the input.

Block `j` = the 10 high window bits (`z / 64 = j`), so the inner multiplier `M_j = −C1 + sdRows C2
j` is constant on it; the 6 low window bits `r` enter the outer rows through the bit sum `bsum (cs6
M) r`.
* `w ≤ 16` (`blkS`): `z = S u + κ`, `r = S d + κ`, the `6 − s` high bits of `r` are the symbolic
  bits `d`.
* `w = 17` (`blkW`): `z = ⌊u / 2⌋`, `r = ⌊d / 2⌋`, 7 symbolic bits, the lowest with weight 0.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2CGEN.Tree
public import QuantumComputationSpecs.A5MSpec.M.LP2C.Cell334
public import QuantumComputationSpecs.A5MSpec.M.LP2D1.Common

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs

namespace LP2Spec.M40.CG

open LP2Spec.M40.Pf LP2Spec.M40.Ev

/-- inner multiplier of block `j` -/
def Mj (c1n c2 j : ℕ) : ℤ := -(c1n : ℤ) + sdRows c2 j

def tq (M : ℤ) (k : ℕ) : ℤ := Int.fdiv M (2 ^ k)

/-- weights of the 6 low window bits (bit `i` ↔ divisor `2^(15−i)`), low bit first -/
def cs6 (M : ℤ) : List ℤ :=
  [2 * tq M 15 + 1, 2 * tq M 14 + 1, 2 * tq M 13 + 1, 2 * tq M 12 + 1, 2 * tq M 11 + 1, 2 * tq M 10 + 1]

/-- the 6 low outer rows at window bits 0 -/
def base6 (M : ℤ) : ℤ :=
  (-tq M 15 - 1) + (-tq M 14 - 1) + (-tq M 13 - 1) + (-tq M 12 - 1) + (-tq M 11 - 1) + (-tq M 10 - 1)

/-- numerator of block `j` at low window bits 0 -/
def H6 (c0 : ℕ) (M : ℤ) (j : ℕ) : ℤ := (c0 : ℤ) + C.outerHi M j + base6 M

theorem outerLo_bsum (M : ℤ) (r : ℕ) : C.outerLo M r = base6 M + bsum (cs6 M) r := by
  have h0 : bitN r 0 = r % 2 := by simp only [bitN]; omega
  have h1 : bitN r 1 = r / 2 % 2 := by simp only [bitN]; omega
  have h2 : bitN r 2 = r / 2 / 2 % 2 := by simp only [bitN]; omega
  have h3 : bitN r 3 = r / 2 / 2 / 2 % 2 := by simp only [bitN]; omega
  have h4 : bitN r 4 = r / 2 / 2 / 2 / 2 % 2 := by simp only [bitN]; omega
  have h5 : bitN r 5 = r / 2 / 2 / 2 / 2 / 2 % 2 := by simp only [bitN]; omega
  simp only [C.outerLo, C.oT, C.ite_bit _ (C.bitN_le _ _)]
  simp only [bsum, cs6, base6, tq, h0, h1, h2, h3, h4, h5]
  ring

theorem gOutC_z (c0 c1n c2 : ℕ) (src : List ℕ) (U j r : ℕ) (hr : r < 64)
    (hz : D1.zWinL src U = 64 * j + r) :
    D1.gOutC c0 c1n c2 src U =
      Int.fdiv (H6 c0 (Mj c1n c2 j) j + bsum (cs6 (Mj c1n c2 j)) r) 16 := by
  have hzi : (64 * j + r) / 2 ^ 6 = j := by norm_num; omega
  simp only [D1.gOutC, hz, hzi]
  rw [C.outerRows_split _ _ _ hr, outerLo_bsum]
  unfold H6 Mj
  congr 1
  ring

/-! ## glue to `AccurateOn` -/

/-- `AccurateOn A A` (pointwise form) from `Good` (sign-magnitude; after LP2C `acc_of_mag`, without its
`0 ≤ g ≤ 100000` hypotheses: the range of the output follows from `Good`). -/
theorem acc_of_good (A : ℕ) (h1 : 2 ≤ A) (h2 : A ≤ 2 ^ 23) (g : ℤ) (hz : zMag A = A + g)
    (hgood : Good (A : ℤ) g) :
    ∀ y : Fin (2 ^ 25), (A : ℤ) ≤ |twosCompInt y| → |twosCompInt y| ≤ A →
      SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z40Fin y) := by
  have herr : |((A + g : ℤ) : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000 := by
    have := hgood
    unfold Good at this
    rwa [Int.cast_natCast] at this
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hx0 : (0 : ℝ) ≤ (A : ℝ) / 2 ^ 23 := by positivity
  have hx1 : (A : ℝ) / 2 ^ 23 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast h2
  have hasin_lo : (A : ℝ) / 2 ^ 23 ≤ Real.arcsin ((A : ℝ) / 2 ^ 23) :=
    (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, hx1⟩).2 (Real.sin_le hx0)
  have hasin_hi : Real.arcsin ((A : ℝ) / 2 ^ 23) ≤ 1.6 :=
    (Real.arcsin_le_pi_div_two _).trans (by linarith)
  obtain ⟨e1, e2⟩ := abs_le.mp herr
  have hsplit : ((A + g : ℤ) : ℝ) / 2 ^ 23 = (A : ℝ) / 2 ^ 23 + (g : ℝ) / 2 ^ 23 := by
    push_cast; ring
  have hgR : (-2 : ℝ) < (g : ℝ) := by
    have h3 : -(1 / 8000000 : ℝ) ≤ (g : ℝ) / 2 ^ 23 := by linarith
    have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 23)).mp h3
    norm_num at h4
    linarith
  have hg1 : -1 ≤ g := by
    have : (-2 : ℤ) < g := by exact_mod_cast hgR
    omega
  have hqR : ((A + g : ℤ) : ℝ) < 2 ^ 24 := by
    have h3 : ((A + g : ℤ) : ℝ) / 2 ^ 23 ≤ 1.6 + 1 / 8000000 := by linarith
    have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 23)).mp h3
    norm_num at h4 ⊢
    linarith
  have hq24 : (A : ℤ) + g < 2 ^ 24 := by exact_mod_cast hqR
  intro y hl hh
  have hA : |twosCompInt y| = A := le_antisymm hh hl
  have hq : z40 A = ((A : ℤ) + g).toNat := by
    rw [z40_pos (by omega), hz]
    have : ((A : ℤ) + g) % 2 ^ 25 = (A : ℤ) + g := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]
  have hqn : (((A : ℤ) + g).toNat : ℤ) = (A : ℤ) + g := Int.toNat_of_nonneg (by omega)
  have hqR' : ((z40 A : ℕ) : ℝ) = ((A + g : ℤ) : ℝ) := by
    rw [hq]
    have : ((((A : ℤ) + g).toNat : ℤ) : ℝ) = (((A : ℤ) + g : ℤ) : ℝ) := by rw [hqn]
    exact_mod_cast this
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
    rw [hqR']
    exact herr
  · rw [if_neg hyp] at hA ⊢
    have hyA : y.val = 2 ^ 25 - A := by
      rw [abs_of_neg (by omega)] at hA; omega
    have hneg := z40_neg_eq (by omega) (by omega) hq1
    have hzv : (z40Fin y).val = 2 ^ 25 - z40 A := by
      simp only [z40Fin, toFin, hyA]; rw [hneg]; exact Nat.mod_eq_of_lt (by omega)
    rw [hzv, if_neg (by omega), hyA]
    have e1' : (((2 ^ 25 - z40 A : ℕ) : ℤ) - 2 ^ 25 : ℤ) = -(z40 A : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2' : (((2 ^ 25 - A : ℕ) : ℤ) - 2 ^ 25 : ℤ) = -(A : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1', e2']
    push_cast
    rw [neg_div, neg_div, Real.arcsin_neg, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring,
      abs_neg, hqR']
    exact herr

/-- `AccurateOn lo hi` from the per-magnitude statement. -/
theorem accOn_of (lo hi : ℕ) (hlo : 2 ≤ lo) (hhi : hi ≤ 8388608)
    (h : ∀ A : ℕ, lo ≤ A → A ≤ hi → ∃ g : ℤ, zMag A = A + g ∧ Good (A : ℤ) g) :
    AccurateOn (lo : ℤ) (hi : ℤ) := by
  intro y hl hh
  have hnn : 0 ≤ |twosCompInt y| := abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |twosCompInt y| = A := ⟨(|twosCompInt y|).toNat, by omega⟩
  rw [hA] at hl hh
  have hl' : lo ≤ A := by exact_mod_cast hl
  have hh' : A ≤ hi := by exact_mod_cast hh
  obtain ⟨g, hz, hgood⟩ := h A hl' hh'
  exact acc_of_good A (by omega) (by omega) g hz hgood y (by rw [hA]) (by rw [hA])

/-! ## `w ≤ 16`: window `z = S u + κ` -/

/-- block check, window `z = 2^s u + κ` (the cell is `1024 · 2^(6−s)` magnitudes ending at `hi`) -/
def blkS (c0 c1n c2 s κ hi : ℕ) (j : ℕ) : Bool :=
  tchk (-(Mj c1n c2 j * 2 ^ (s + 1))) ((cs6 (Mj c1n c2 j)).drop s) ((hi : ℤ) - 2 ^ (6 - s) * (j : ℤ))
    (H6 c0 (Mj c1n c2 j) j + bsum ((cs6 (Mj c1n c2 j)).take s) κ) 1

theorem cell_S (c0 c1n c2 : ℕ) (src : List ℕ) (s S N κ u0 lo hi : ℕ)
    (hs : s ≤ 6) (hS : S = 2 ^ s) (hN : N = 2 ^ (6 - s)) (hNS : S * N = 64) (hκ : κ < S)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 8388608) (hu0 : u0 + hi = 8388608) (hsize : lo + 1024 * N = hi + 1)
    (hg : ∀ U, 8388608 - hi ≤ U → U ≤ 8388608 - lo → gOut U = D1.gOutC c0 c1n c2 src U)
    (hz : ∀ u, u < 1024 * N → D1.zWinL src (u0 + u) = S * u + κ)
    (hb : ∀ j, j < 1024 → blkS c0 c1n c2 s κ hi j = true)
    (lo' hi' : ℤ) (e1 : lo' = (lo : ℤ)) (e2 : hi' = (hi : ℤ)) : AccurateOn lo' hi' := by
  subst e1 e2
  apply accOn_of lo hi hlo hhi
  intro A hA1 hA2
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hNS; omega
    · exact h
  -- block index and offset
  obtain ⟨u, hu⟩ : ∃ u, u = hi - A := ⟨_, rfl⟩
  have hu1 : u < 1024 * N := by omega
  obtain ⟨j, hj⟩ : ∃ j, j = u / N := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = u % N := ⟨_, rfl⟩
  have hd1 : d < N := by rw [hd]; exact Nat.mod_lt _ hNpos
  have hj1 : j < 1024 := by
    rw [hj]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu1)
  have hujd : u = N * j + d := by rw [hj, hd]; exact (Nat.div_add_mod u N).symm
  have hSd : S * d + S ≤ S * N := by
    have := Nat.mul_le_mul_left S (show d + 1 ≤ N by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hr : S * d + κ < 64 := by omega
  have hzz : D1.zWinL src (u0 + u) = 64 * j + (S * d + κ) := by
    rw [hz u hu1, hujd, Nat.mul_add, ← Nat.mul_assoc, hNS]
    ring
  have hU : 2 ^ 23 - A = u0 + u := by omega
  -- model output
  have hlen : ((cs6 (Mj c1n c2 j)).take s).length = s := by
    rw [List.length_take]; simp only [cs6, List.length_cons, List.length_nil]; omega
  have hsplit : bsum (cs6 (Mj c1n c2 j)) (S * d + κ) =
      bsum ((cs6 (Mj c1n c2 j)).take s) κ + bsum ((cs6 (Mj c1n c2 j)).drop s) d := by
    have := bsum_split ((cs6 (Mj c1n c2 j)).take s) ((cs6 (Mj c1n c2 j)).drop s) κ d
      (by rw [hlen, ← hS]; exact hκ)
    rw [List.take_append_drop, hlen, ← hS] at this
    exact this
  have hzm : zMag A = (A : ℤ) + Int.fdiv (H6 c0 (Mj c1n c2 j) j + bsum ((cs6 (Mj c1n c2 j)).take s) κ +
      bsum ((cs6 (Mj c1n c2 j)).drop s) d) 16 := by
    unfold zMag
    rw [if_neg (by omega), hU, hg _ (by omega) (by omega), gOutC_z c0 c1n c2 src _ j _ hr hzz, hsplit,
      add_assoc]
  refine ⟨_, hzm, ?_⟩
  have hdl : ((cs6 (Mj c1n c2 j)).drop s).length = 6 - s := by
    rw [List.length_drop]; simp only [cs6, List.length_cons, List.length_nil]
  have hgd := tchk_sound _ _ _ _ _ (hb j hj1) d (by rw [hdl, ← hN]; exact hd1)
  have hAe : (hi : ℤ) - 2 ^ (6 - s) * (j : ℤ) - ((1 : ℕ) : ℤ) * (d : ℤ) = (A : ℤ) := by
    have h1 : ((N : ℕ) : ℤ) = 2 ^ (6 - s) := by rw [hN]; push_cast; rfl
    have h2 : (u : ℤ) = (N : ℤ) * (j : ℤ) + (d : ℤ) := by exact_mod_cast hujd
    have h3 : (u : ℤ) = (hi : ℤ) - (A : ℤ) := by omega
    rw [← h1]; push_cast; linarith
  rw [hAe] at hgd
  exact hgd

/-! ## `w = 17`: window `z = ⌊u / 2⌋` -/

/-- block check, window `z = ⌊u / 2⌋` (the cell is `1024 · 128` magnitudes ending at `hi`) -/
def blkW (c0 c1n c2 hi : ℕ) (j : ℕ) : Bool :=
  tchk (-(Mj c1n c2 j)) (0 :: cs6 (Mj c1n c2 j)) ((hi : ℤ) - 128 * (j : ℤ)) (H6 c0 (Mj c1n c2 j) j) 1

theorem cell_W (c0 c1n c2 : ℕ) (src : List ℕ) (u0 lo hi : ℕ)
    (hlo : 2 ≤ lo) (hhi : hi ≤ 8388608) (hu0 : u0 + hi = 8388608) (hsize : lo + 131072 = hi + 1)
    (hg : ∀ U, 8388608 - hi ≤ U → U ≤ 8388608 - lo → gOut U = D1.gOutC c0 c1n c2 src U)
    (hz : ∀ u, u < 131072 → D1.zWinL src (u0 + u) = u / 2)
    (hb : ∀ j, j < 1024 → blkW c0 c1n c2 hi j = true)
    (lo' hi' : ℤ) (e1 : lo' = (lo : ℤ)) (e2 : hi' = (hi : ℤ)) : AccurateOn lo' hi' := by
  subst e1 e2
  apply accOn_of lo hi hlo hhi
  intro A hA1 hA2
  obtain ⟨u, hu⟩ : ∃ u, u = hi - A := ⟨_, rfl⟩
  have hu1 : u < 131072 := by omega
  obtain ⟨j, hj⟩ : ∃ j, j = u / 128 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = u % 128 := ⟨_, rfl⟩
  have hd1 : d < 128 := by omega
  have hj1 : j < 1024 := by omega
  have hzz : D1.zWinL src (u0 + u) = 64 * j + d / 2 := by rw [hz u hu1]; omega
  have hU : 2 ^ 23 - A = u0 + u := by omega
  have hsplit : bsum (0 :: cs6 (Mj c1n c2 j)) d = bsum (cs6 (Mj c1n c2 j)) (d / 2) := by
    simp only [bsum, mul_zero, zero_add]
  have hzm : zMag A = (A : ℤ) + Int.fdiv (H6 c0 (Mj c1n c2 j) j + bsum (0 :: cs6 (Mj c1n c2 j)) d) 16 := by
    unfold zMag
    rw [if_neg (by omega), hU, hg _ (by omega) (by omega), gOutC_z c0 c1n c2 src _ j _ (by omega) hzz, hsplit]
  refine ⟨_, hzm, ?_⟩
  have hgd := tchk_sound _ _ _ _ _ (hb j hj1) d (by simp only [cs6, List.length_cons, List.length_nil]; omega)
  have hAe : (hi : ℤ) - 128 * (j : ℤ) - ((1 : ℕ) : ℤ) * (d : ℤ) = (A : ℤ) := by omega
  rw [hAe] at hgd
  exact hgd

end LP2Spec.M40.CG
