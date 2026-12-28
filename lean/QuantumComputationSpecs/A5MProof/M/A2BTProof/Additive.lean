/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The body adds to the `b` register (part ① of `body_b_wires`).

`body_additive`: for every `y` and every `b`, `bv (runG body (inp y b)) = (b + bv (runG body (inp y
0))) % 2^25`.

Proof. The body is cut at the four segments that mention the `b` wires: `b_add_Y · S1 · b_add_C0 ·
S2 · horner_outer_fwd · S3 · b_unconj · S4`. Two runs (inputs `b` and `0`) are compared. `S1 … S4`
mention no `b` wire (`noB`, checked syntactically), so the two runs keep agreeing outside `b` and
their `b` values do not move. `b_add_Y` is `addY_run`; `b_add_C0` and `b_unconj` multiply the
difference by the sign factor (`c0_stage`, `unconj_stage`), the sign wire 24 is not targeted in
between (`noT`); `horner_outer_fwd` keeps the difference (`outer_stage`). The premises of the block
theorems (scratch wires / block ancillas are 0) come from the syntactic zero tracker `zstep` and the
two facts of `C0Bridge.lean` (wires 102, 107 after `b_add_C0`). No truth table and no case split
over `y` is used.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddC0
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddOuter
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.C0Bridge
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP1Proof.B1 (sW)
open LP1FSpec.Outer (ancQ)

/-- frontend_U_fwd · gap · walk_load -/
def S1 : List GInstr := G5P2Spec.Data.frontendUFwd ++ G5P2Spec.Data.gap0 ++ G5P2Spec.walkLoad
/-- barrel_fwd · gap · horner_inner_fwd -/
def S2 : List GInstr := G5P1Spec.Data.barrelFwd ++ G5P1Spec.Data.gap1 ++ G5P1Spec.Data.hornerInnerFwd
/-- guard_restore -/
def S3 : List GInstr := G5P1Spec.Data.guardRestore
/-- horner_inner_rev … joint_walk · frontend_U_rev -/
def S4 : List GInstr :=
  G5P1Spec.Data.hornerInnerRev ++ G5P1Spec.Data.barrelRev ++ G5P1Spec.Data.gap2 ++ G5P1Spec.sliceA ++
    G5P2Spec.post

theorem body_segs : G5P2Spec.body = G5P2Spec.Data.bAddY ++ (S1 ++ (G5P1Spec.Data.bAddC0 ++ (S2 ++
    (G5P1Spec.Data.hornerOuterFwd ++ (S3 ++ (G5P1Spec.Data.bUnconj ++ S4)))))) := by
  simp only [G5P2Spec.body, G5P2Spec.pre, G5P1Spec.sliceC, G5P1Spec.sliceB, S1, S2, S3, S4,
    List.append_assoc]

/-- the literal chunks of `S1` -/
def ch1 : List (List GInstr) := [
  G5P2Spec.Data.frontendUFwd_00, G5P2Spec.Data.gap0_00, G5P2Spec.Data.walkLoad0_00,
  G5P2Spec.Data.walkLoad0_01, G5P2Spec.Data.walkLoad0_02, G5P2Spec.Data.walkLoad0_03,
  G5P2Spec.Data.walkLoad0_04, G5P2Spec.Data.walkLoad0_05, G5P2Spec.Data.walkLoad0_06,
  G5P2Spec.Data.walkLoad0_07, G5P2Spec.Data.walkLoad0_08, G5P2Spec.Data.walkLoad0_09,
  G5P2Spec.Data.walkLoad0_10, G5P2Spec.Data.walkLoad1_00, G5P2Spec.Data.walkLoad1_01,
  G5P2Spec.Data.walkLoad1_02, G5P2Spec.Data.walkLoad1_03, G5P2Spec.Data.walkLoad1_04,
  G5P2Spec.Data.walkLoad1_05, G5P2Spec.Data.walkLoad1_06, G5P2Spec.Data.walkLoad1_07,
  G5P2Spec.Data.walkLoad1_08, G5P2Spec.Data.walkLoad1_09, G5P2Spec.Data.walkLoad1_10,
  G5P2Spec.Data.walkLoad2_00, G5P2Spec.Data.walkLoad2_01, G5P2Spec.Data.walkLoad2_02,
  G5P2Spec.Data.walkLoad2_03, G5P2Spec.Data.walkLoad2_04, G5P2Spec.Data.walkLoad2_05,
  G5P2Spec.Data.walkLoad2_06, G5P2Spec.Data.walkLoad2_07, G5P2Spec.Data.walkLoad2_08,
  G5P2Spec.Data.walkLoad2_09, G5P2Spec.Data.walkLoad2_10, G5P2Spec.Data.walkLoad3_00,
  G5P2Spec.Data.walkLoad3_01, G5P2Spec.Data.walkLoad3_02, G5P2Spec.Data.walkLoad3_03,
  G5P2Spec.Data.walkLoad3_04, G5P2Spec.Data.walkLoad3_05, G5P2Spec.Data.walkLoad3_06,
  G5P2Spec.Data.walkLoad3_07, G5P2Spec.Data.walkLoad3_08, G5P2Spec.Data.walkLoad3_09,
  G5P2Spec.Data.walkLoad3_10]

/-- the literal chunks of `S2` -/
def ch2 : List (List GInstr) := [
  G5P1Spec.Data.barrelFwd_00, G5P1Spec.Data.barrelFwd_01, G5P1Spec.Data.gap1_00,
  G5P1Spec.Data.hornerInnerFwd_00, G5P1Spec.Data.hornerInnerFwd_01, G5P1Spec.Data.hornerInnerFwd_02,
  G5P1Spec.Data.hornerInnerFwd_03, G5P1Spec.Data.hornerInnerFwd_04, G5P1Spec.Data.hornerInnerFwd_05,
  G5P1Spec.Data.hornerInnerFwd_06, G5P1Spec.Data.hornerInnerFwd_07, G5P1Spec.Data.hornerInnerFwd_08]

/-- the literal chunks of `S3` -/
def ch3 : List (List GInstr) := [
  G5P1Spec.Data.guardRestore_00, G5P1Spec.Data.guardRestore_01, G5P1Spec.Data.guardRestore_02,
  G5P1Spec.Data.guardRestore_03, G5P1Spec.Data.guardRestore_04, G5P1Spec.Data.guardRestore_05,
  G5P1Spec.Data.guardRestore_06, G5P1Spec.Data.guardRestore_07, G5P1Spec.Data.guardRestore_08,
  G5P1Spec.Data.guardRestore_09, G5P1Spec.Data.guardRestore_10, G5P1Spec.Data.guardRestore_11,
  G5P1Spec.Data.guardRestore_12, G5P1Spec.Data.guardRestore_13, G5P1Spec.Data.guardRestore_14,
  G5P1Spec.Data.guardRestore_15, G5P1Spec.Data.guardRestore_16, G5P1Spec.Data.guardRestore_17,
  G5P1Spec.Data.guardRestore_18, G5P1Spec.Data.guardRestore_19, G5P1Spec.Data.guardRestore_20]

/-- the literal chunks of `S4` -/
def ch4 : List (List GInstr) := [
  G5P1Spec.Data.hornerInnerRev_00, G5P1Spec.Data.hornerInnerRev_01, G5P1Spec.Data.hornerInnerRev_02,
  G5P1Spec.Data.hornerInnerRev_03, G5P1Spec.Data.hornerInnerRev_04, G5P1Spec.Data.hornerInnerRev_05,
  G5P1Spec.Data.hornerInnerRev_06, G5P1Spec.Data.hornerInnerRev_07, G5P1Spec.Data.hornerInnerRev_08,
  G5P1Spec.Data.barrelRev_00, G5P1Spec.Data.barrelRev_01, G5P1Spec.Data.gap2_00,
  G5P1Spec.Data.unlookup_00, G5P1Spec.Data.jointWalk_00, G5P1Spec.Data.jointWalk_01,
  G5P1Spec.Data.jointWalk_02, G5P1Spec.Data.jointWalk_03, G5P1Spec.Data.jointWalk_04,
  G5P1Spec.Data.jointWalk_05, G5P1Spec.Data.jointWalk_06, G5P1Spec.Data.jointWalk_07,
  G5P1Spec.Data.jointWalk_08, G5P1Spec.Data.jointWalk_09, G5P1Spec.Data.jointWalk_10,
  G5P1Spec.Data.jointWalk_11, G5P1Spec.Data.jointWalk_12, G5P1Spec.Data.jointWalk_13,
  G5P1Spec.Data.jointWalk_14, G5P1Spec.Data.jointWalk_15, G5P1Spec.Data.jointWalk_16,
  G5P1Spec.Data.jointWalk_17, G5P1Spec.Data.jointWalk_18, G5P1Spec.Data.jointWalk_19,
  G5P1Spec.Data.jointWalk_20, G5P1Spec.Data.jointWalk_21, G5P1Spec.Data.jointWalk_22,
  G5P1Spec.Data.jointWalk_23, G5P1Spec.Data.jointWalk_24, G5P1Spec.Data.jointWalk_25,
  G5P1Spec.Data.jointWalk_26, G5P1Spec.Data.jointWalk_27, G5P1Spec.Data.jointWalk_28,
  G5P1Spec.Data.jointWalk_29, G5P1Spec.Data.jointWalk_30, G5P1Spec.Data.jointWalk_31,
  G5P2Spec.Data.frontendURev_00]

/-! `S1 … S4` as flattened chunk lists: the kernel checks below run chunk by chunk (unfolding the
long left-nested appends of the data segments is what costs memory). -/

theorem S1_ch : S1 = ch1.flatten := by
  simp only [S1, ch1, G5P2Spec.walkLoad, G5P2Spec.Data.frontendUFwd, G5P2Spec.Data.gap0,
    G5P2Spec.Data.walkLoad0, G5P2Spec.Data.walkLoad1, G5P2Spec.Data.walkLoad2,
    G5P2Spec.Data.walkLoad3, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem S2_ch : S2 = ch2.flatten := by
  simp only [S2, ch2, G5P1Spec.Data.barrelFwd, G5P1Spec.Data.gap1, G5P1Spec.Data.hornerInnerFwd,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem S3_ch : S3 = ch3.flatten := by
  simp only [S3, ch3, G5P1Spec.Data.guardRestore, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

theorem S4_ch : S4 = ch4.flatten := by
  simp only [S4, ch4, G5P1Spec.sliceA, G5P2Spec.post, G5P1Spec.Data.hornerInnerRev,
    G5P1Spec.Data.barrelRev, G5P1Spec.Data.gap2, G5P1Spec.Data.unlookup, G5P1Spec.Data.jointWalk,
    G5P2Spec.Data.frontendURev, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

/-! ## Syntactic checks (kernel) -/

set_option maxRecDepth 1000000 in
theorem nb1 : S1.all noB = true := by
  rw [S1_ch, List.all_flatten]
  decide +kernel
set_option maxRecDepth 1000000 in
theorem nb2 : S2.all noB = true := by
  rw [S2_ch, List.all_flatten]
  decide +kernel
set_option maxRecDepth 1000000 in
theorem nb3 : S3.all noB = true := by
  rw [S3_ch, List.all_flatten]
  decide +kernel
set_option maxRecDepth 1000000 in
theorem nb4 : S4.all noB = true := by
  rw [S4_ch, List.all_flatten]
  decide +kernel

set_option maxRecDepth 1000000 in
theorem nt_a : G5P1Spec.Data.bAddC0.all (noT 24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem nt_b : S2.all (noT 24) = true := by
  rw [S2_ch, List.all_flatten]
  decide +kernel
set_option maxRecDepth 1000000 in
theorem nt_c : G5P1Spec.Data.hornerOuterFwd.all (noT 24) = true := by
  rw [outer_chunks, List.all_flatten]
  decide +kernel
set_option maxRecDepth 1000000 in
theorem nt_d : S3.all (noT 24) = true := by
  rw [S3_ch, List.all_flatten]
  decide +kernel
/-- the sign wire 24 is not targeted from `b_add_C0` to the end of `guard_restore` -/
theorem nt24 : (G5P1Spec.Data.bAddC0 ++ (S2 ++ (G5P1Spec.Data.hornerOuterFwd ++ S3))).all (noT 24) =
    true := by
  rw [List.all_append, List.all_append, List.all_append, nt_a, nt_b, nt_c, nt_d]
  rfl

/-- zero mask of the input: the 58 work wires -/
def Z0 : ℕ := 2 ^ 108 - 2 ^ 50
/-- zero mask after the first 24 chunks of `S1` (the middle of walk_load) -/
def Z1m : ℕ := 243388915243820045087367015432192
/-- zero mask before `b_add_C0` -/
def Z1 : ℕ := 245924216444276519652959117639680
/-- zero mask after `b_add_C0`: the tracked wires and wires 102, 107 (`c0_clean`) -/
def Z2 : ℕ := 323231106331485625277849958088704
/-- zero mask before `horner_outer_fwd` -/
def Z3 : ℕ := 323231096660079068360816560439296

theorem z0 : ∀ w : Fin 108, Z0.testBit w.val = true → 50 ≤ w.val := by decide +kernel

set_option maxRecDepth 1000000 in
theorem zr1a : (ch1.take 24).foldl (fun z c ↦ c.foldl zstep z) Z0 = Z1m := by decide +kernel

set_option maxRecDepth 1000000 in
theorem zr1b : (ch1.drop 24).foldl (fun z c ↦ c.foldl zstep z) Z1m = Z1 := by decide +kernel

/-- the tracker over `S1` -/
theorem zr1 : S1.foldl zstep Z0 = Z1 := by
  rw [S1_ch, List.foldl_flatten, ← List.take_append_drop 24 ch1, List.foldl_append, zr1a, zr1b]

set_option maxRecDepth 1000000 in
/-- the tracker over `b_add_C0`, with wires 102 and 107 added -/
theorem zr2 : (G5P1Spec.Data.bAddC0.foldl zstep Z1) ||| 2 ^ 102 ||| 2 ^ 107 = Z2 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem zr3c : ch2.foldl (fun z c ↦ c.foldl zstep z) Z2 = Z3 := by decide +kernel

/-- the tracker over `S2` -/
theorem zr3 : S2.foldl zstep Z2 = Z3 := by
  rw [S2_ch, List.foldl_flatten, zr3c]

theorem zc1 : ∀ w : Fin 108, (w.val = 51 ∨ w.val = 52 ∨ w.val = 53 ∨ w.val = 101 ∨ w.val = 106 ∨
    w.val = 107) → Z1.testBit w.val = true := by decide +kernel

theorem zc3 : (ancQ.all fun q ↦ Z3.testBit (q % 108)) = true := by decide +kernel

/-! ## The states between the segments -/

def m2 (y c : ℕ) : BitAssignment 108 := brun S1 (inp y c)
def m3 (y c : ℕ) : BitAssignment 108 := brun G5P1Spec.Data.bAddC0 (m2 y c)
def m4 (y c : ℕ) : BitAssignment 108 := brun S2 (m3 y c)
def m5 (y c : ℕ) : BitAssignment 108 := brun G5P1Spec.Data.hornerOuterFwd (m4 y c)
def m6 (y c : ℕ) : BitAssignment 108 := brun S3 (m5 y c)
def m7 (y c : ℕ) : BitAssignment 108 := brun G5P1Spec.Data.bUnconj (m6 y c)
def m8 (y c : ℕ) : BitAssignment 108 := brun S4 (m7 y c)

theorem zi2 (y c : ℕ) : ZInv Z1 (m2 y c) := by
  rw [← zr1]
  exact zrun_sound S1 Z0 _ fun w hw ↦ inp_hi y c (z0 w hw) w.isLt

theorem scr2 (y c : ℕ) : Scr0 (m2 y c) := fun w hw ↦ zi2 y c w (zc1 w hw)

theorem zi3 (y c : ℕ) : ZInv Z2 (m3 y c) := by
  have a := zrun_sound G5P1Spec.Data.bAddC0 Z1 _ (zi2 y c)
  obtain ⟨c102, c107⟩ := c0_clean (m2 y c) (scr2 y c)
  rw [← zr2]
  intro w hw
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow] at hw
  rcases Bool.or_eq_true _ _ |>.mp hw with h1 | h1
  · rcases Bool.or_eq_true _ _ |>.mp h1 with h2 | h2
    · exact a w h2
    · have e : w = ⟨102, by omega⟩ := Fin.ext (of_decide_eq_true h2).symm
      subst e
      exact (getW_of_lt _ (by omega : 102 < 108)).symm.trans c102
  · have e : w = ⟨107, by omega⟩ := Fin.ext (of_decide_eq_true h1).symm
    subst e
    exact (getW_of_lt _ (by omega : 107 < 108)).symm.trans c107

theorem val4 (y c : ℕ) : LP1FProof.D.valid (m4 y c) := by
  refine valid_of_Z Z3 _ ?_ zc3
  rw [← zr3]
  exact zrun_sound S2 Z2 _ (zi3 y c)

/-- the sign wire is the same before `b_add_C0` and before `b_unconj` -/
theorem sign6 (y c : ℕ) : m6 y c sW = m2 y c sW := by
  have e : m6 y c = brun (G5P1Spec.Data.bAddC0 ++ (S2 ++ (G5P1Spec.Data.hornerOuterFwd ++ S3)))
      (m2 y c) := by
    simp only [brun_append]
    rfl
  rw [e]
  exact brun_noT 24 _ _ nt24 sW rfl

theorem inp_offB (y c c' : ℕ) : OffB (inp y c) (inp y c') := by
  intro w hw
  have hn : ¬(25 ≤ w.val ∧ w.val < 50) := of_decide_eq_false hw
  by_cases h25 : w.val < 25
  · simp only [inp, if_pos h25]
  · have h50 : ¬ w.val < 50 := fun h ↦ hn ⟨by omega, h⟩
    simp only [inp, if_neg h25, if_neg h50]

theorem bv_inp (y c : ℕ) (hc : c < 2 ^ 25) : bv (inp y c) = c :=
  bv_of_bits _ c hc fun i ↦ inp_mid y c i.isLt _

theorem bq_frame (l : List GInstr) (hl : l.all noB = true) (β : BitAssignment 108) :
    bq (brun l β) = bq β := by
  unfold bq
  rw [bv_congr (brun_frameB l β hl)]

/-- **the difference of the `b` values of two runs is the difference of the inputs** -/
theorem add_core (y c c' : ℕ) (hc : c < 2 ^ 25) (hc' : c' < 2 ^ 25) :
    bq (m8 y c) - bq (m8 y c') = (c : ZMod (2 ^ 25)) - (c' : ZMod (2 ^ 25)) := by
  have h1 := inp_offB y c c'
  have h2 : OffB (m2 y c) (m2 y c') := brun_offB S1 nb1 h1
  obtain ⟨h3, d3⟩ := c0_stage (m2 y c) (m2 y c') h2 (scr2 y c) (scr2 y c')
  have h4 : OffB (m4 y c) (m4 y c') := brun_offB S2 nb2 h3
  obtain ⟨h5, d5⟩ := outer_stage (m4 y c) (m4 y c') h4 (val4 y c) (val4 y c')
  have h6 : OffB (m6 y c) (m6 y c') := brun_offB S3 nb3 h5
  obtain ⟨-, d7⟩ := unconj_stage (m6 y c) (m6 y c') h6
  have e2 : bq (m2 y c) - bq (m2 y c') = (c : ZMod (2 ^ 25)) - (c' : ZMod (2 ^ 25)) := by
    unfold m2
    rw [bq_frame S1 nb1, bq_frame S1 nb1]
    unfold bq
    rw [bv_inp y c hc, bv_inp y c' hc']
  have e4 : bq (m4 y c) - bq (m4 y c') = bq (m3 y c) - bq (m3 y c') := by
    unfold m4
    rw [bq_frame S2 nb2, bq_frame S2 nb2]
  have e6 : bq (m6 y c) - bq (m6 y c') = bq (m5 y c) - bq (m5 y c') := by
    unfold m6
    rw [bq_frame S3 nb3, bq_frame S3 nb3]
  have e8 : bq (m8 y c) - bq (m8 y c') = bq (m7 y c) - bq (m7 y c') := by
    unfold m8
    rw [bq_frame S4 nb4, bq_frame S4 nb4]
  change bq (m3 y c) - bq (m3 y c') = _ at d3
  change bq (m5 y c) - bq (m5 y c') = _ at d5
  change bq (m7 y c) - bq (m7 y c') = _ at d7
  rw [e8, d7, e6, d5, e4, d3, e2, sign6 y c, ← mul_assoc, sg_mul_self, one_mul]

/-- **the body adds to `b`**: the output `b` for the input `(y, b)` is `b` plus the output `b`
for the input `(y, 0)`, mod `2^25` -/
theorem body_additive (y b : ℕ) :
    bv (runG G5P2Spec.body (inp y b)) = (b + bv (runG G5P2Spec.body (inp y 0))) % 2 ^ 25 := by
  have hm : ∀ c : ℕ, runG G5P2Spec.body (inp y c) = m8 y ((c + y) % 2 ^ 25) := by
    intro c
    rw [runG_eq, body_segs]
    simp only [brun_append]
    rw [addY_run]
    rfl
  rw [hm, hm]
  have h := add_core y ((b + y) % 2 ^ 25) ((0 + y) % 2 ^ 25) (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity))
  unfold bq at h
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_zero] at h
  have e : ((bv (m8 y ((b + y) % 2 ^ 25)) : ℕ) : ZMod (2 ^ 25)) =
      ((b + bv (m8 y ((0 + y) % 2 ^ 25)) : ℕ) : ZMod (2 ^ 25)) := by
    rw [Nat.cast_add]
    linear_combination h
  have e2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp e
  rw [Nat.mod_eq_of_lt (bv_lt _)] at e2
  exact e2

end A2BTProof
