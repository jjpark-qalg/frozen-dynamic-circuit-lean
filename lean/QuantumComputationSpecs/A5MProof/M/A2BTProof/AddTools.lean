/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Generic tools for the additivity of the `b` register (`Additive.lean`).

* `noB`, `brun_offB`, `brun_frameB` — a list that mentions no wire of `b` (25–49) leaves `b` alone
  and its action on the other wires does not depend on `b`;
* `noT`, `brun_noT` — a list that never targets wire `q` leaves it unchanged;
* `zstep`, `zrun_sound` — a syntactic tracker of wires known to be 0;
* `cdG`, `cd_run` — the classical run `brun` of the instruction list of an L-P1 code list equals the
  piece run `LP1Proof.runL` on inputs where the side conditions `okL` hold;
* `bv`, `bq` — the value of the `b` register as a number and in `ZMod (2^25)`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddY
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Syntax

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof
open LP1Proof (Pc runL okL)
open LP1Proof.B1 (Cd toPc)

/-! ## Lists that do not mention the `b` register -/

/-- is `q` a wire of the `b` register? -/
def inB (q : ℕ) : Bool := decide (25 ≤ q ∧ q < 50)

/-- two assignments agree outside the `b` register -/
def OffB (β β' : BitAssignment 108) : Prop := ∀ w : Fin 108, inB w.val = false → β w = β' w

/-- the instruction mentions no `b` wire (only the instructions that act classically matter) -/
def noB : GInstr → Bool
  | .base (.ccx a b t) => !inB a && !inB b && !inB t
  | .base (.cx c t) => !inB c && !inB t
  | .base (.x q) => !inB q
  | .base (.hmr q _) => !inB q
  | _ => true

theorem getW_offB {β β' : BitAssignment 108} (h : OffB β β') {q : ℕ} (hq : inB q = false) :
    getW β q = getW β' q := by
  unfold getW
  split
  · exact h _ hq
  · rfl

theorem setW_offB {β β' : BitAssignment 108} (h : OffB β β') (t : ℕ) {x x' : ZMod 2}
    (hx : x = x') : OffB (setW β t x) (setW β' t x') := by
  intro w hw
  simp only [setW]
  split
  · exact hx
  · exact h w hw

theorem bstep_offB {β β' : BitAssignment 108} (h : OffB β β') (i : GInstr) (hi : noB i = true) :
    OffB (bstep β i) (bstep β' i) := by
  cases i with
  | base k =>
    cases k with
    | ccx a b t =>
      simp only [noB, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact setW_offB h t (by rw [getW_offB h hi.2, getW_offB h hi.1.1, getW_offB h hi.1.2])
    | cx c t =>
      simp only [noB, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact setW_offB h t (by rw [getW_offB h hi.2, getW_offB h hi.1])
    | x q =>
      simp only [noB, Bool.not_eq_true'] at hi
      exact setW_offB h q (by rw [getW_offB h hi])
    | hmr q v => exact setW_offB h q rfl
    | r q => exact h
    | z q => exact h
    | cz a c => exact h
    | czIf a c v => exact h
  | condZ q v => exact h
  | condCZ a c v => exact h

theorem brun_offB : ∀ (l : List GInstr) {β β' : BitAssignment 108}, l.all noB = true →
    OffB β β' → OffB (brun l β) (brun l β')
  | [], _, _, _, h => h
  | i :: l, β, β', hl, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hl
      exact brun_offB l hl.2 (bstep_offB h i hl.1)

theorem bstep_frameB (β : BitAssignment 108) (i : GInstr) (hi : noB i = true) (w : Fin 108)
    (hw : inB w.val = true) : bstep β i w = β w := by
  have key : ∀ (t : ℕ) (x : ZMod 2), inB t = false → setW β t x w = β w := by
    intro t x ht
    simp only [setW]
    rw [if_neg]
    intro e
    rw [e, ht] at hw
    cases hw
  cases i with
  | base k =>
    cases k with
    | ccx a b t =>
      simp only [noB, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact key t _ hi.2
    | cx c t =>
      simp only [noB, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact key t _ hi.2
    | x q =>
      simp only [noB, Bool.not_eq_true'] at hi
      exact key q _ hi
    | hmr q v =>
      simp only [noB, Bool.not_eq_true'] at hi
      exact key q _ hi
    | r q => rfl
    | z q => rfl
    | cz a c => rfl
    | czIf a c v => rfl
  | condZ q v => rfl
  | condCZ a c v => rfl

theorem brun_frameB : ∀ (l : List GInstr) (β : BitAssignment 108), l.all noB = true →
    ∀ w : Fin 108, inB w.val = true → brun l β w = β w
  | [], _, _, _, _ => rfl
  | i :: l, β, hl, w, hw => by
      simp only [List.all_cons, Bool.and_eq_true] at hl
      exact (brun_frameB l _ hl.2 w hw).trans (bstep_frameB β i hl.1 w hw)

/-! ## Lists that never target one wire -/

/-- the instruction does not target wire `q` -/
def noT (q : ℕ) : GInstr → Bool
  | .base (.ccx _ _ t) => t != q
  | .base (.cx _ t) => t != q
  | .base (.x t) => t != q
  | .base (.hmr t _) => t != q
  | _ => true

theorem bstep_noT (β : BitAssignment 108) (q : ℕ) (i : GInstr) (hi : noT q i = true) (w : Fin 108)
    (hw : w.val = q) : bstep β i w = β w := by
  have key : ∀ (t : ℕ) (x : ZMod 2), t ≠ q → setW β t x w = β w := by
    intro t x ht
    simp only [setW]
    rw [if_neg]
    intro e
    exact ht (e.symm.trans hw)
  cases i with
  | base k =>
    cases k with
    | ccx a b t =>
      simp only [noT, bne_iff_ne, ne_eq] at hi
      exact key t _ hi
    | cx c t =>
      simp only [noT, bne_iff_ne, ne_eq] at hi
      exact key t _ hi
    | x t =>
      simp only [noT, bne_iff_ne, ne_eq] at hi
      exact key t _ hi
    | hmr t v =>
      simp only [noT, bne_iff_ne, ne_eq] at hi
      exact key t _ hi
    | r q => rfl
    | z q => rfl
    | cz a c => rfl
    | czIf a c v => rfl
  | condZ q v => rfl
  | condCZ a c v => rfl

theorem brun_noT (q : ℕ) : ∀ (l : List GInstr) (β : BitAssignment 108), l.all (noT q) = true →
    ∀ w : Fin 108, w.val = q → brun l β w = β w
  | [], _, _, _, _ => rfl
  | i :: l, β, hl, w, hw => by
      simp only [List.all_cons, Bool.and_eq_true] at hl
      exact (brun_noT q l _ hl.2 w hw).trans (bstep_noT β q i hl.1 w hw)

/-! ## A syntactic tracker of zero wires -/

/-- one step: `Z` is a bit mask of wires known to be 0 -/
def zstep (Z : ℕ) : GInstr → ℕ
  | .base (.hmr q _) => Z ||| 2 ^ q
  | .base (.cx c t) => if Z.testBit c then Z else Z ^^^ (Z &&& 2 ^ t)
  | .base (.ccx a b t) => if Z.testBit a || Z.testBit b then Z else Z ^^^ (Z &&& 2 ^ t)
  | .base (.x q) => Z ^^^ (Z &&& 2 ^ q)
  | _ => Z

/-- every wire of the mask is 0 -/
def ZInv (Z : ℕ) (β : BitAssignment 108) : Prop := ∀ w : Fin 108, Z.testBit w.val = true → β w = 0

theorem zget {Z : ℕ} {β : BitAssignment 108} (h : ZInv Z β) {c : ℕ} (hc : Z.testBit c = true) :
    getW β c = 0 := by
  unfold getW
  split
  · exact h _ hc
  · rfl

theorem zclear {Z : ℕ} {β : BitAssignment 108} (h : ZInv Z β) (t : ℕ) (x : ZMod 2) :
    ZInv (Z ^^^ (Z &&& 2 ^ t)) (setW β t x) := by
  intro w hw
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hw
  simp only [setW]
  by_cases e : t = w.val
  · rw [decide_eq_true e] at hw
    simp at hw
  · rw [if_neg (fun e' ↦ e e'.symm)]
    rw [decide_eq_false e] at hw
    simp only [Bool.and_false, Bool.xor_false] at hw
    exact h w hw

theorem zkeep {Z : ℕ} {β : BitAssignment 108} (h : ZInv Z β) (t : ℕ) (x : ZMod 2)
    (hx : x = getW β t) : ZInv Z (setW β t x) := by
  intro w hw
  simp only [setW]
  split
  · rename_i e
    rw [hx, ← e, getW_of_lt β w.isLt]
    exact h w hw
  · exact h w hw

theorem zstep_sound {Z : ℕ} {β : BitAssignment 108} (h : ZInv Z β) (i : GInstr) :
    ZInv (zstep Z i) (bstep β i) := by
  cases i with
  | base k =>
    cases k with
    | ccx a b t =>
      simp only [zstep, bstep]
      split_ifs with hc
      · refine zkeep h t _ ?_
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h1
        · rw [zget h h1, zero_mul, add_zero]
        · rw [zget h h1, mul_zero, add_zero]
      · exact zclear h t _
    | cx c t =>
      simp only [zstep, bstep]
      split_ifs with hc
      · exact zkeep h t _ (by rw [zget h hc, add_zero])
      · exact zclear h t _
    | x q => exact zclear h q _
    | hmr q v =>
      intro w hw
      simp only [zstep] at hw
      rw [Nat.testBit_or, Nat.testBit_two_pow] at hw
      simp only [bstep, setW]
      by_cases e : w.val = q
      · rw [if_pos e]
      · rw [if_neg e]
        rcases Bool.or_eq_true _ _ |>.mp hw with h1 | h1
        · exact h w h1
        · exact absurd (of_decide_eq_true h1).symm e
    | r q => exact h
    | z q => exact h
    | cz a c => exact h
    | czIf a c v => exact h
  | condZ q v => exact h
  | condCZ a c v => exact h

theorem zrun_sound : ∀ (l : List GInstr) (Z : ℕ) (β : BitAssignment 108), ZInv Z β →
    ZInv (l.foldl zstep Z) (brun l β)
  | [], _, _, h => h
  | i :: l, _, _, h => zrun_sound l _ _ (zstep_sound h i)

/-! ## Code lists of the L-P1 proofs as instruction lists -/

/-- the instructions of a code (pairing rule of `LP1Spec.translate`) -/
def cdG : Cd → List GInstr
  | .cx c t => [.base (.cx c t)]
  | .x q => [.base (.x q)]
  | .ac a b t => [.base (.r t), .base (.ccx a b t)]
  | .au a b t => [.base (.hmr t 0), .base (.czIf a b 0)]
  | .hm v q => [.base (.hmr q v)]

/-- the code is well formed (`toPc` is not `idle`) -/
def wfCd : Cd → Bool
  | .cx c t => decide (c < 108 ∧ t < 108 ∧ c ≠ t)
  | .x q => decide (q < 108)
  | .ac a b t => decide (a < 108 ∧ b < 108 ∧ t < 108 ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t)
  | .au a b t => decide (a < 108 ∧ b < 108 ∧ t < 108 ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t)
  | .hm _ q => decide (q < 108)

theorem setW_eq_update (β : BitAssignment 108) {t : ℕ} (ht : t < 108) (x : ZMod 2) :
    setW β t x = Function.update β ⟨t, ht⟩ x := by
  funext w
  simp only [setW, Function.update_apply]
  by_cases e : w.val = t
  · rw [if_pos e, if_pos (Fin.ext e)]
  · rw [if_neg e, if_neg (fun e' ↦ e (congrArg Fin.val e'))]

theorem cd_step (R : ℕ → BitAssignment 108 → ZMod 2) (cst : ℕ → ZMod 2) (c : Cd)
    (hw : wfCd c = true) (β : BitAssignment 108) (hok : (toPc c).ok R cst β) :
    brun (cdG c) β = (toPc c).map β := by
  cases c with
  | cx c t =>
    have h : c < 108 ∧ t < 108 ∧ c ≠ t := by simpa [wfCd] using hw
    simp only [toPc, dif_pos h, Pc.map, cdG, brun, bstep]
    rw [cnotPerm_apply_of_ne (fun e ↦ h.2.2 (congrArg Fin.val e)), setW_eq_update β h.2.1,
      getW_of_lt β h.1, getW_of_lt β h.2.1]
  | x q =>
    have h : q < 108 := by simpa [wfCd] using hw
    simp only [toPc, dif_pos h, Pc.map, cdG, brun, bstep]
    rw [xPerm_apply, setW_eq_update β h, getW_of_lt β h]
  | ac a b t =>
    have h : a < 108 ∧ b < 108 ∧ t < 108 ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [wfCd] using hw
    simp only [toPc, dif_pos h, Pc.map, cdG, brun, bstep]
    rw [toffPerm_apply_of_ne ⟨fun e ↦ h.2.2.2.1 (congrArg Fin.val e),
      fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e), fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e)⟩,
      setW_eq_update β h.2.2.1, getW_of_lt β h.1, getW_of_lt β h.2.1, getW_of_lt β h.2.2.1]
  | au a b t =>
    have h : a < 108 ∧ b < 108 ∧ t < 108 ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [wfCd] using hw
    simp only [toPc, dif_pos h, Pc.ok] at hok
    simp only [toPc, dif_pos h, Pc.map, cdG, brun, bstep]
    rw [toffPerm_apply_of_ne ⟨fun e ↦ h.2.2.2.1 (congrArg Fin.val e),
      fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e), fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e)⟩,
      setW_eq_update β h.2.2.1, hok, CharTwo.add_self_eq_zero]
  | hm v q =>
    have h : q < 108 := by simpa [wfCd] using hw
    simp only [toPc, dif_pos h, Pc.map, cdG, brun, bstep]
    rw [setW_eq_update β h]

/-- **the classical run of the instruction list of a code list is the piece run**, on
inputs where the side conditions hold -/
theorem cd_run (R : ℕ → BitAssignment 108 → ZMod 2) (cst : ℕ → ZMod 2) :
    ∀ (cs : List Cd), cs.all wfCd = true → ∀ β : BitAssignment 108,
      okL R cst (cs.map toPc) β → brun (cs.flatMap cdG) β = runL (cs.map toPc) β
  | [], _, _, _ => rfl
  | c :: cs, hw, β, hok => by
      simp only [List.all_cons, Bool.and_eq_true] at hw
      rw [List.flatMap_cons, brun_append, cd_step R cst c hw.1 β hok.1]
      exact cd_run R cst cs hw.2 _ hok.2

/-! ## The value of the `b` register -/

/-- wire of bit `i` of `b` -/
def bw (i : Fin 25) : Fin 108 := ⟨25 + i.val, by omega⟩

/-- the value of the `b` register -/
def bv (β : BitAssignment 108) : ℕ := ∑ i : Fin 25, (β (bw i)).val * 2 ^ (i : ℕ)

/-- the value of the `b` register in `ZMod (2^25)` -/
def bq (β : BitAssignment 108) : ZMod (2 ^ 25) := (bv β : ℕ)

theorem bv_lt (β : BitAssignment 108) : bv β < 2 ^ 25 := LP1Proof.sum_lt 25 (fun i ↦ β (bw i))

theorem bv_congr {β γ : BitAssignment 108} (h : ∀ w : Fin 108, inB w.val = true → β w = γ w) :
    bv β = bv γ := by
  unfold bv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h (bw i) (by simp only [bw, inB]; exact decide_eq_true ⟨by omega, by omega⟩)]

theorem bv_bit (β : BitAssignment 108) (i : Fin 25) : β (bw i) = bz (bv β) i := by
  have h := LP1Proof.sum_testBit 25 (fun j ↦ β (bw j)) i
  rw [dif_pos i.isLt, Nat.testBit_eq_decide_div_mod_eq] at h
  change decide (bv β / 2 ^ (i : ℕ) % 2 = 1) = decide (β (bw i) = 1) at h
  unfold bz
  rcases LP1Spec.bit_cases (β (bw i)) with e | e
  · rw [e] at h ⊢
    have h2 : ¬ bv β / 2 ^ (i : ℕ) % 2 = 1 := by
      intro h3
      rw [decide_eq_true h3] at h
      exact absurd h (by decide)
    have h4 : bv β / 2 ^ (i : ℕ) % 2 = 0 := by omega
    rw [h4]; rfl
  · rw [e] at h ⊢
    have h3 : bv β / 2 ^ (i : ℕ) % 2 = 1 := by
      by_contra h3
      rw [decide_eq_false h3] at h
      exact absurd h (by decide)
    rw [h3]; rfl

theorem bv_of_bits (β : BitAssignment 108) (c : ℕ) (hc : c < 2 ^ 25)
    (h : ∀ i : Fin 25, β (bw i) = bz c i) : bv β = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold bv
  rw [LP1Proof.sum_testBit 25 (fun i ↦ β (bw i)) j]
  by_cases hj : j < 25
  · rw [dif_pos hj, h ⟨j, hj⟩, Nat.testBit_eq_decide_div_mod_eq]
    unfold bz
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ j) with e | e <;> rw [e] <;> decide
  · rw [dif_neg hj]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hc
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

end A2BTProof
