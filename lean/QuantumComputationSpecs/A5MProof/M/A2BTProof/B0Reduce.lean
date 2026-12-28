/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The statement `body_b0` reduced to an arithmetic identity about the first third of the body.

* `bq_m8` — the value of `b` after the body, in `ZMod (2^25)`: `b_out = c + sg s · (c0 + ⌊(tl +
  addend) / 8⌋)`, where `c` is `b` after `b_add_Y`, `s` the sign wire, `c0` the value of the C0 word
  wires after walk_load (state `m2`), `tl` the three guard bits and `addend` the
  `LP1FProof.D.addend` before `horner_outer_fwd` (state `m4`).
* `zC_cast` — `zC y = y ± evalReg …` in `ZMod (2^25)`.
* `body_b0_of_eval` — **conditional**: if for every code `y` `c0 + ⌊(tl + addend) / 8⌋ = evalReg
  (uLow |Y|) (vOfC |Y|) (wordOf |Y|)` in `ZMod (2^25)`, then the statement of `body_b0` holds. The
  hypothesis mentions only the states `m2`, `m4`, i.e. the instructions before `horner_outer_fwd`
  (12,848 of 38,376 after `b_add_Y`), and only wires outside `b`. `body_b0` itself is proved in `WordFinal.lean`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Additive
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Front
public import QuantumComputationSpecs.A5MSpec.M.A2BTProof.Reduce

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP1Proof.B1 (sW regV c0W)
open LP1FProof (D.g D.valid D.addend)
open LP2Spec.M40 (absY)
open G4BrSpec (evalReg uLow wordOf)

/-- value form of `outer_stage` -/
theorem bq_outer (β : BitAssignment 108) (hv : D.valid β) :
    bq (brun G5P1Spec.Data.hornerOuterFwd β) =
      bq β + (((tl β + D.addend β) / 8 : ℕ) : ZMod (2 ^ 25)) := by
  rw [outer_run β hv]
  have s1 := g_split β
  unfold ov at s1
  rw [regVal_tW] at s1
  have l1 := tl_lt (D.g β)
  have l0 := tl_lt β
  have b1 : bv (D.g β) = ((tl β + D.addend β) / 8 + bv β) % 2 ^ 25 := by omega
  unfold bq
  rw [b1, ZMod.natCast_mod, Nat.cast_add]
  ring

/-- the part of the table that the circuit adds: the C0 word after walk_load plus the outer addend
(with the guard bits), as a number -/
def evC (y c : ℕ) : ℕ := regV c0W (m2 y c) + (tl (m4 y c) + D.addend (m4 y c)) / 8

/-- **the value of `b` after the body** (all inputs) -/
theorem bq_m8 (y c : ℕ) (hc : c < 2 ^ 25) :
    bq (m8 y c) = (c : ZMod (2 ^ 25)) + sg (m2 y c sW) * ((evC y c : ℕ) : ZMod (2 ^ 25)) := by
  have e2 : bq (m2 y c) = (c : ZMod (2 ^ 25)) := by
    unfold m2
    rw [bq_frame S1 nb1]
    unfold bq
    rw [bv_inp y c hc]
  have e3 : bq (m3 y c) = (if m2 y c sW = 0 then bq (m2 y c) else -1 - bq (m2 y c)) +
      ((regV c0W (m2 y c) : ℕ) : ZMod (2 ^ 25)) := by
    unfold m3
    rw [c0_run _ (scr2 y c), bq_g]
  have e4 : bq (m4 y c) = bq (m3 y c) := by
    unfold m4
    rw [bq_frame S2 nb2]
  have e5 : bq (m5 y c) = bq (m4 y c) +
      (((tl (m4 y c) + D.addend (m4 y c)) / 8 : ℕ) : ZMod (2 ^ 25)) := by
    unfold m5
    rw [bq_outer _ (val4 y c)]
  have e6 : bq (m6 y c) = bq (m5 y c) := by
    unfold m6
    rw [bq_frame S3 nb3]
  have e7 : bq (m7 y c) = if m2 y c sW = 0 then bq (m6 y c) else -1 - bq (m6 y c) := by
    unfold m7
    rw [bq_unconj, sign6]
  have e8 : bq (m8 y c) = bq (m7 y c) := by
    unfold m8
    rw [bq_frame S4 nb4]
  rw [e8, e7, e6, e5, e4, e3, e2]
  unfold sg evC
  rw [Nat.cast_add]
  split_ifs <;> ring

theorem body_run_m8 (y c : ℕ) : runG G5P2Spec.body (inp y c) = m8 y ((c + y) % 2 ^ 25) := by
  rw [runG_eq, body_segs]
  simp only [brun_append]
  rw [addY_run]
  rfl

set_option maxRecDepth 1000000 in
theorem ntw24 : G5P2Spec.walkLoad.all (noT 24) = true := by decide +kernel

/-- the sign wire before `b_add_C0` is bit 24 of the code -/
theorem sign2 (y c : ℕ) (hy : y < 2 ^ 25) : m2 y c sW = bz y 24 := by
  have e : m2 y c = brun G5P2Spec.walkLoad (inp (uy y) c) := by
    change brun (seg2 ++ G5P2Spec.walkLoad) (inp y c) = _
    rw [brun_append, front_run hy]
  rw [e, brun_noT 24 _ _ ntw24 sW rfl, ← bz_uy_24]
  exact inp_lo (uy y) c (by omega : 24 < 25) (by decide)

theorem cast_emod_toNat (x : ℤ) :
    (((x % 2 ^ 25).toNat : ℕ) : ZMod (2 ^ 25)) = (x : ZMod (2 ^ 25)) := by
  have h : (((x % 2 ^ 25).toNat : ℕ) : ℤ) = x % ((2 ^ 25 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    norm_num
  have h2 := congrArg (Int.cast : ℤ → ZMod (2 ^ 25)) h
  rw [Int.cast_natCast, ZMod.intCast_mod] at h2
  exact h2

/-- **`zC` in `ZMod (2^25)`**: `y + E` for a non-negative code, `y - E` for a negative one, with
`E = evalReg (uLow |Y|) (vOfC |Y|) (wordOf |Y|)` -/
theorem zC_cast (y : Fin (2 ^ 25)) :
    (((zC y).val : ℕ) : ZMod (2 ^ 25)) = (y.val : ZMod (2 ^ 25)) + sg (bz y.val 24) *
      ((evalReg (uLow (absY y.val)) (vOfC (absY y.val)) (wordOf (absY y.val)) : ℤ) : ZMod (2 ^ 25)) := by
  have hy := y.isLt
  rw [zC_val, ZMod.natCast_mod]
  unfold zCNat zCMag sg bz absY
  by_cases h : y.val < 2 ^ 24
  · have h0 : y.val / 2 ^ 24 % 2 = 0 := by omega
    simp only [if_pos h, h0, Nat.cast_zero, if_true]
    rw [cast_emod_toNat]
    push_cast
    ring
  · have h1 : y.val / 2 ^ 24 % 2 = 1 := by omega
    simp only [if_neg h, h1, Nat.cast_one]
    rw [cast_emod_toNat, if_neg (by decide)]
    have h3 : (2 ^ 25 - y.val) + y.val = 2 ^ 25 := by omega
    have h4 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 25)) h3
    rw [ZMod.natCast_self, Nat.cast_add] at h4
    have h5 : ((2 ^ 25 - y.val : ℕ) : ZMod (2 ^ 25)) = -(y.val : ZMod (2 ^ 25)) := by
      linear_combination h4
    rw [Int.cast_neg, Int.cast_add, Int.cast_natCast, h5]
    ring

/-- **[conditional] `body_b0` from an identity about the states before `horner_outer_fwd`.**
The hypothesis `hE` is not proved in this file. -/
theorem body_b0_of_eval
    (hE : ∀ y : Fin (2 ^ 25), ((evC y.val y.val : ℕ) : ZMod (2 ^ 25)) =
      ((evalReg (uLow (absY y.val)) (vOfC (absY y.val)) (wordOf (absY y.val)) : ℤ) : ZMod (2 ^ 25)))
    (y : Fin (2 ^ 25)) (i : ℕ) (hi : i < 25) :
    runG G5P2Spec.body (inp y.val 0) ⟨25 + i, by unfold N; omega⟩ = bz (zC y).val i := by
  have hy := y.isLt
  have hm : runG G5P2Spec.body (inp y.val 0) = m8 y.val y.val := by
    rw [body_run_m8, Nat.zero_add, Nat.mod_eq_of_lt hy]
  have hq : bq (m8 y.val y.val) = (((zC y).val : ℕ) : ZMod (2 ^ 25)) := by
    rw [bq_m8 y.val y.val hy, sign2 y.val y.val hy, hE y, zC_cast]
  unfold bq at hq
  have e2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hq
  rw [Nat.mod_eq_of_lt (bv_lt _), Nat.mod_eq_of_lt (zC y).isLt] at e2
  have hbit := bv_bit (m8 y.val y.val) ⟨i, hi⟩
  rw [e2] at hbit
  rw [hm]
  exact hbit

end A2BTProof
