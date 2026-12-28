/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The action of `b_add_C0` and `b_unconj` on the `b` register, for the additivity of `b`
(`Additive.lean`).

* `c0_run` — `brun bAddC0 β = LP1Proof.B1.g β` when the six scratch wires are 0 (the L-P1 theorems
  `run_valid`, `runL_eq_g`, moved to the instruction list by `cd_run`);
* `c0_stage` — two runs that agree outside `b`: they still agree outside `b` after `b_add_C0`, and
  the difference of the `b` values is multiplied by `sg s` (`s` = wire 24, the sign);
* `unconj_stage` — the same for `b_unconj` (25 `CX 24 →b`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddTools
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Close
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BAddC0
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BUnconj

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof
open LP1Proof (Pc runL okL)
open LP1Proof.B1 (Cd toPc codes regV bW sW c0W scratchW M25 bNew)

/-! ## Conjugation by the sign -/

/-- the sign factor: `1` for `s = 0`, `-1` for `s = 1` -/
def sg (s : ZMod 2) : ZMod (2 ^ 25) := if s = 0 then 1 else -1

theorem sg_mul_self (s : ZMod 2) : sg s * sg s = 1 := by
  unfold sg
  split_ifs <;> ring

theorem xor_M (b : ℕ) (hb : b < 2 ^ 25) : b ^^^ (2 ^ 25 - 1) = 2 ^ 25 - 1 - b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show 2 ^ 25 - 1 - b = 2 ^ 25 - (b + 1) by omega,
    Nat.testBit_two_pow_sub_succ hb]
  by_cases hi : i < 25
  · simp [hi]
  · have : b.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, this]

/-- `b ⊕ s·(2^25 - 1)` in `ZMod (2^25)` -/
theorem cj_cast (s : ZMod 2) (b : ℕ) (hb : b < 2 ^ 25) :
    ((b ^^^ s.val * M25 : ℕ) : ZMod (2 ^ 25)) = if s = 0 then (b : ZMod (2 ^ 25)) else -1 - b := by
  rcases bit_cases s with e | e
  · subst e
    rw [if_pos rfl, ZMod.val_zero, Nat.zero_mul, Nat.xor_zero]
  · subst e
    rw [if_neg (by decide), show (1 : ZMod 2).val = 1 from rfl, Nat.one_mul]
    unfold M25
    rw [xor_M b hb]
    have h1 : (2 ^ 25 - 1 - b) + (1 + b) = 2 ^ 25 := by omega
    have h2 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 25)) h1
    rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h2
    linear_combination h2

/-! ## `b_add_C0` -/

set_option maxRecDepth 100000 in
theorem c0_data : G5P1Spec.Data.bAddC0 = codes.flatMap cdG := by decide +kernel

set_option maxRecDepth 100000 in
theorem c0_wf : codes.all wfCd = true := by decide +kernel

/-- the six scratch wires of `b_add_C0` are 0 -/
def Scr0 (β : BitAssignment 108) : Prop :=
  ∀ w : Fin 108, (w.val = 51 ∨ w.val = 52 ∨ w.val = 53 ∨ w.val = 101 ∨ w.val = 106 ∨ w.val = 107) →
    β w = 0

theorem scr_cases : ∀ j : Fin 6, (scratchW j).val = 51 ∨ (scratchW j).val = 52 ∨
    (scratchW j).val = 53 ∨ (scratchW j).val = 101 ∨ (scratchW j).val = 106 ∨
    (scratchW j).val = 107 := by decide

/-- **the classical run of `b_add_C0` is the data function `g`** when the scratch wires
are 0 -/
theorem c0_run (β : BitAssignment 108) (hs : Scr0 β) :
    brun G5P1Spec.Data.bAddC0 β = LP1Proof.B1.g β := by
  have hv : LP1Proof.B1.valid (fun _ ↦ regV c0W β) β :=
    ⟨(Nat.mod_eq_of_lt (LP1Proof.sum_lt 23 _)).symm, fun j ↦ hs _ (scr_cases j)⟩
  rw [c0_data, cd_run _ _ codes c0_wf β (LP1Proof.B1.run_valid _ β hv).1]
  exact LP1Proof.B1.runL_eq_g _ β hv

theorem bz_testBit (c i : ℕ) : bz c i = if c.testBit i then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bz
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ i) with e | e <;> rw [e] <;> simp

theorem bv_g (β : BitAssignment 108) : bv (LP1Proof.B1.g β) = bNew β := by
  refine bv_of_bits _ _ (Nat.mod_lt _ (by positivity)) fun i ↦ ?_
  rw [bz_testBit]
  exact LP1Proof.B1.g_b β i

theorem c0W_off : ∀ i : Fin 23, inB (c0W i).val = false := by decide

theorem bq_g (β : BitAssignment 108) :
    bq (LP1Proof.B1.g β) =
      (if β sW = 0 then bq β else -1 - bq β) + ((regV c0W β : ℕ) : ZMod (2 ^ 25)) := by
  unfold bq
  rw [bv_g]
  unfold bNew
  rw [ZMod.natCast_mod, Nat.cast_add]
  have e : regV bW β = bv β := rfl
  rw [e, cj_cast _ _ (bv_lt β)]

theorem c0_stage (β β' : BitAssignment 108) (h : OffB β β') (hs : Scr0 β) (hs' : Scr0 β') :
    OffB (brun G5P1Spec.Data.bAddC0 β) (brun G5P1Spec.Data.bAddC0 β') ∧
      bq (brun G5P1Spec.Data.bAddC0 β) - bq (brun G5P1Spec.Data.bAddC0 β') =
        sg (β sW) * (bq β - bq β') := by
  rw [c0_run β hs, c0_run β' hs']
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · have hnb : ¬(25 ≤ w.val ∧ w.val < 50) := by simpa [inB] using hw
    rw [LP1Proof.B1.g_nb β w hnb, LP1Proof.B1.g_nb β' w hnb, h w hw]
  · have e1 : β' sW = β sW := (h sW (by decide)).symm
    have e2 : regV c0W β' = regV c0W β := by
      unfold regV
      exact Finset.sum_congr rfl fun i _ ↦ by rw [h (c0W i) (c0W_off i)]
    rw [bq_g, bq_g, e1, e2]
    unfold sg
    split_ifs <;> ring

/-! ## `b_unconj` -/

theorem cxfan (c : ℕ) (hc : c < 108) : ∀ (ts : List ℕ) (β : BitAssignment 108), c ∉ ts →
    ts.Nodup → (∀ t ∈ ts, t < 108) →
    brun (ts.map fun t ↦ GInstr.base (.cx c t)) β =
      fun w ↦ if w.val ∈ ts then β w + β ⟨c, hc⟩ else β w
  | [], β, _, _, _ => by
      funext w
      simp [brun]
  | t :: ts, β, hc', hn, hlt => by
      have hct : c ≠ t := fun e ↦ hc' (e ▸ List.mem_cons_self)
      have hts : t ∉ ts := (List.nodup_cons.mp hn).1
      have ht : t < 108 := hlt t List.mem_cons_self
      rw [List.map_cons]
      change brun _ (setW β t (getW β t + getW β c)) = _
      rw [cxfan c hc ts _ (fun h ↦ hc' (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp hn).2
        (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx))]
      funext w
      have hcw : setW β t (getW β t + getW β c) ⟨c, hc⟩ = β ⟨c, hc⟩ := by
        simp only [setW]
        rw [if_neg hct]
      rw [hcw]
      by_cases e : w.val = t
      · have h1 : w.val ∉ ts := e ▸ hts
        have h2 : setW β t (getW β t + getW β c) w = getW β t + getW β c := by
          simp only [setW]
          rw [if_pos e]
        rw [if_neg h1, if_pos (by rw [e]; exact List.mem_cons_self), h2, getW_of_lt β hc,
          getW_of_lt β ht]
        have : w = ⟨t, ht⟩ := Fin.ext e
        rw [this]
      · have h2 : setW β t (getW β t + getW β c) w = β w := by
          simp only [setW]
          rw [if_neg e]
        rw [h2]
        by_cases m : w.val ∈ ts
        · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
        · rw [if_neg m, if_neg (by
            intro hm
            rcases List.mem_cons.mp hm with h3 | h3
            · exact e h3
            · exact m h3)]

theorem unconj_data : G5P1Spec.Data.bUnconj =
    (List.range' 25 25).map fun t ↦ GInstr.base (.cx 24 t) := by decide

theorem mem_brange : ∀ w : Fin 108, (w.val ∈ List.range' 25 25) = (inB w.val = true) := by
  decide

theorem unconj_run (β : BitAssignment 108) :
    brun G5P1Spec.Data.bUnconj β = fun w ↦ if inB w.val = true then β w + β sW else β w := by
  rw [unconj_data, cxfan 24 (by omega) _ β (by decide) (by decide) (by decide)]
  funext w
  simp only [mem_brange w]
  rfl

theorem bq_unconj (β : BitAssignment 108) :
    bq (brun G5P1Spec.Data.bUnconj β) = if β sW = 0 then bq β else -1 - bq β := by
  have e : bv (brun G5P1Spec.Data.bUnconj β) = regV bW β ^^^ (β sW).val * M25 := by
    rw [LP1Proof.B1.xor_eq β, Finset.sum_range (fun j ↦ (LP1Proof.B1.xv β j).val * 2 ^ j)]
    unfold bv
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unconj_run, LP1Proof.B1.xv_eq β i i.isLt]
    change (if inB (bw i).val = true then β (bw i) + β sW else β (bw i)).val * 2 ^ (i : ℕ) = _
    rw [if_pos (by simp only [bw, inB]; exact decide_eq_true ⟨by omega, by omega⟩), add_comm]
    rfl
  unfold bq
  rw [e]
  have e' : regV bW β = bv β := rfl
  rw [e', cj_cast _ _ (bv_lt β)]

theorem unconj_stage (β β' : BitAssignment 108) (h : OffB β β') :
    OffB (brun G5P1Spec.Data.bUnconj β) (brun G5P1Spec.Data.bUnconj β') ∧
      bq (brun G5P1Spec.Data.bUnconj β) - bq (brun G5P1Spec.Data.bUnconj β') =
        sg (β sW) * (bq β - bq β') := by
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · rw [unconj_run, unconj_run]
    simp only [hw, Bool.false_eq_true, if_false]
    exact h w hw
  · have e1 : β' sW = β sW := (h sW (by decide)).symm
    rw [bq_unconj, bq_unconj, e1]
    unfold sg
    split_ifs <;> ring

end A2BTProof
