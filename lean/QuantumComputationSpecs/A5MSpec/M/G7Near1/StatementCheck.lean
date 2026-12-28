/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Part of the statement: `posCheckS_sound` in `G7Near1/Statement.lean` is about this checker.

θ = N / Dn (Dn = 2^23 · 8 000 000, from `LP2Spec/Check.lean`); π is enclosed by the 20-digit
constants `Pf.PiL / (2 Sc) < π/2 < Pf.PiH / (2 Sc)` of `LP2Proof/Near1.lean`.
* lower side `lowT Y N` (θ ≤ arcsin(Y/2^23)): θ ≤ PiL/(2 Sc) and the 11-term sine upper polynomial
  `S11(θ) = Σ_{i<11} (−1)^i θ^(2i+1)/(2i+1)!` (ends with `+θ^21/21!`) satisfies `S11(θ) ≤ Y/2^23`,
  checked as `2^23 · 21! Dn^21 S11 ≤ Y · 21! Dn^21` with positive / negative terms on separate
  sides.
* upper side `upT Y N` (arcsin(Y/2^23) ≤ θ): the π/2 branch `PiH/(2 Sc) ≤ θ`, or `Y/2^23 ≤ S8(θ)`
  with the 8-term lower polynomial (ends with `−θ^15/15!`), checked times `15! Dn^15`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Near1

@[expose] public section

namespace LP2Spec.M40.G7

open LP2Spec.M40.Pf

/-- lower certificate (`θ = N / Dn ≤ arcsin (Y / 2^23)`). -/
def lowT (Y N : ℕ) : Bool :=
  decide (2 * Sc * N ≤ PiL * Dn) &&
    decide (2 ^ 23 * (51090942171709440000 * N * Dn ^ 20 + 425757851430912000 * N ^ 5 * Dn ^ 16 +
        140792940288000 * N ^ 9 * Dn ^ 12 + 8204716800 * N ^ 13 * Dn ^ 8 + 143640 * N ^ 17 * Dn ^ 4 +
        N ^ 21) ≤
      Y * 51090942171709440000 * Dn ^ 21 +
        2 ^ 23 * (8515157028618240000 * N ^ 3 * Dn ^ 18 + 10137091700736000 * N ^ 7 * Dn ^ 14 +
          1279935820800 * N ^ 11 * Dn ^ 10 + 39070080 * N ^ 15 * Dn ^ 6 + 420 * N ^ 19 * Dn ^ 2))

/-- upper certificate (`arcsin (Y / 2^23) ≤ θ = N / Dn`), with the π/2 branch. -/
def upT (Y N : ℕ) : Bool :=
  decide (PiH * Dn ≤ 2 * Sc * N) ||
    decide (Y * 1307674368000 * Dn ^ 15 +
        2 ^ 23 * (217945728000 * N ^ 3 * Dn ^ 12 + 259459200 * N ^ 7 * Dn ^ 8 + 32760 * N ^ 11 * Dn ^ 4 +
          N ^ 15) ≤
      2 ^ 23 * (1307674368000 * N * Dn ^ 14 + 10897286400 * N ^ 5 * Dn ^ 10 + 3603600 * N ^ 9 * Dn ^ 6 +
        210 * N ^ 13 * Dn ^ 2))

/-- accuracy certificate for a positive input `Y` and output `q` (units of `2^-23`). -/
def okT (Y q : ℕ) : Bool :=
  decide (8388608 ≤ 8000000 * q) && lowT Y (8000000 * q - 8388608) && upT Y (8000000 * q + 8388608)

/-- per-magnitude band test on the integer model (as `posCheck` / `posCheckN`). -/
def posCheckS (A : ℕ) : Bool :=
  let q := z40 A
  decide (1 ≤ A) && decide (A ≤ 2 ^ 23) && decide (q < 2 ^ 24) && okT A q

end LP2Spec.M40.G7
