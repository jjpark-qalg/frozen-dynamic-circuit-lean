/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Kernel-checkable per-point accuracy test for the integer model `LP2Spec.M40.z40`.

Truncation now ≤ θ^13/13! ≈ 4e-13 (θ ≤ 0.64). New here: `posCheck` (the per-magnitude test on the
integer model).

θ = A / D with D = 2^23 · 8 000 000, so `q / 2^23 ∓ 1/8 000 000 = (8 000 000 q ∓ 2^23) / D`. The
test is sound only where `2 A ≤ 3 D` (θ ≤ 3/2), i.e. it is false (incomplete, not unsound) near |y|
= 1.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Model

@[expose] public section

namespace LP2Spec.M40

/-- Common denominator `2^23 · 8 000 000` (`ε = 1.25e-7 = 2^23 / D`). -/
def Dn : ℕ := 2 ^ 23 * 8000000

/-- `θ ≤ arcsin (Y / 2^23)` certificate for `θ = A / D`, via `sin θ ≤ U(θ)` where
`U(θ) = Σ_{i=0}^{6} (−1)^i θ^(2i+1)/(2i+1)!` (7 terms, ends with `+θ^13/13!`), checked as
`2^23 · 13! D^13 · U(θ) ≤ Y · 13! D^13` with positive and negative terms on separate sides. -/
def lowS (Y A : ℕ) : Bool :=
  2 ^ 23 * (6227020800 * A * Dn ^ 12 + 51891840 * A ^ 5 * Dn ^ 8 + 17160 * A ^ 9 * Dn ^ 4 + A ^ 13) ≤
    Y * 6227020800 * Dn ^ 13 +
      2 ^ 23 * (1037836800 * A ^ 3 * Dn ^ 10 + 1235520 * A ^ 7 * Dn ^ 6 + 156 * A ^ 11 * Dn ^ 2)

/-- `arcsin (Y / 2^23) ≤ θ` certificate for `θ = A / D`, via `L(θ) ≤ sin θ` where
`L(θ) = Σ_{i=0}^{5} (−1)^i θ^(2i+1)/(2i+1)!` (6 terms, ends with `−θ^11/11!`), checked as
`Y · 11! D^11 ≤ 2^23 · 11! D^11 · L(θ)`. -/
def upS (Y A : ℕ) : Bool :=
  Y * 39916800 * Dn ^ 11 +
      2 ^ 23 * (6652800 * A ^ 3 * Dn ^ 8 + 7920 * A ^ 7 * Dn ^ 4 + A ^ 11) ≤
    2 ^ 23 * (39916800 * A * Dn ^ 10 + 332640 * A ^ 5 * Dn ^ 6 + 110 * A ^ 9 * Dn ^ 2)

/-- Accuracy certificate for a positive input `Y` and output `q` (both in units of `2^-23`):
`|q/2^23 − arcsin(Y/2^23)| ≤ 2^23 / D = 1.25e-7`. -/
def ptOK (Y q : ℕ) : Bool :=
  8388608 ≤ 8000000 * q && 2 * (8000000 * q + 8388608) ≤ 3 * Dn &&
    lowS Y (8000000 * q - 8388608) && upS Y (8000000 * q + 8388608)

/-- Per-magnitude test on the integer model: `1 ≤ A ≤ 2^23`, the model output `q = z40 A` for `+A` is
positive (`q < 2^24`), and `ptOK A q`.  (The negative input `2^25 − A` is not evaluated: `z40` is
sign-magnitude, see `z40_odd`.) -/
def posCheck (A : ℕ) : Bool :=
  let q := z40 A
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && ptOK A q

/-- `checkTree f d lo` checks `f` on `lo, …, lo + 2^d − 1` with recursion depth `d`. -/
def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

theorem checkTree_spec (f : ℕ → Bool) :
    ∀ d lo, checkTree f d lo = true → ∀ j, j < 2 ^ d → f (lo + j) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h j hj
    have : j = 0 := by omega
    subst this
    simpa [checkTree] using h
  | succ d ih =>
    intro lo h j hj
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hj' : j < 2 ^ d
    · exact ih lo h.1 j hj'
    · have := ih (lo + 2 ^ d) h.2 (j - 2 ^ d) (by rw [pow_succ] at hj; omega)
      rwa [show lo + 2 ^ d + (j - 2 ^ d) = lo + j by omega] at this

end LP2Spec.M40
