/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Glue from block kernel checks of `posCheckS` to `AccurateOn` for one cell. Uses the `G7Near1`
checker soundness (`accurate_of_posCheckS`) and `LP2Spec` `checkTree_spec`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G7Near1.Sound
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs LP2Spec.M40 LP2Spec.M40.G7

namespace LP2Spec.M40.G7B

/-- `k` blocks of `2^d` magnitudes starting at `lo`, each passing `checkTree posCheckS d`, give
`AccurateOn lo' hi` for `lo' = lo` and `hi = lo + k 2^d - 1`. -/
theorem cell_of_blocks (lo d k : ℕ) (lo' hi : ℤ) (hlo : lo' = (lo : ℤ))
    (hhi : hi = (lo : ℤ) + ((k * 2 ^ d : ℕ) : ℤ) - 1)
    (h : ∀ i, i < k → checkTree posCheckS d (lo + 2 ^ d * i) = true) : AccurateOn lo' hi := by
  have hall : ∀ j, j < k * 2 ^ d → posCheckS (lo + j) = true := by
    intro j hj
    have hp : 0 < 2 ^ d := Nat.pow_pos (by norm_num)
    have hq : j / 2 ^ d < k := (Nat.div_lt_iff_lt_mul hp).2 hj
    have := checkTree_spec _ d _ (h (j / 2 ^ d) hq) (j % 2 ^ d) (Nat.mod_lt _ hp)
    rwa [show lo + 2 ^ d * (j / 2 ^ d) + j % 2 ^ d = lo + j by
      rw [Nat.add_assoc, Nat.div_add_mod]] at this
  intro y hl hh
  subst hlo hhi
  exact accurate_of_posCheckS lo (k * 2 ^ d) hall y hl hh

/-- Chain two adjacent ranges (`b' = b + 1`). -/
theorem union' {a b b' c : ℤ} (h1 : AccurateOn a b) (h2 : AccurateOn b' c) (hb : b' = b + 1) :
    AccurateOn a c := by
  subst hb
  exact accurateOn_union h1 h2

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.cell_of_blocks
#print axioms LP2Spec.M40.G7B.union'
