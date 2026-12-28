/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The circuit body as lists of its literal chunks, for the hybrid check (`Hyb.lean`, `HybInit.lean`).

* `chunksPre` — the 47 chunks before `b_add_C0` (b_add_Y, frontend_U_fwd, gap, walk_load);
* `chunksC0` — the chunks of `b_add_C0`;
* `chunksRest` — the 114 chunks after it (barrel_fwd … joint_walk, frontend_U_rev);
* `body_chunks` — `body = chunksPre.flatten ++ (bAddC0 ++ chunksRest.flatten)`;
* `body_varBound` — the store variables of the body are `b0 … b135`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybInit
public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof

def chunksPre : List (List GInstr) := [
  G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00, G5P2Spec.Data.gap0_00, G5P2Spec.Data.walkLoad0_00,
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

def chunksC0 : List (List GInstr) := [
  G5P1Spec.Data.bAddC0_00, G5P1Spec.Data.bAddC0_01]

def chunksRest : List (List GInstr) := [
  G5P1Spec.Data.barrelFwd_00, G5P1Spec.Data.barrelFwd_01, G5P1Spec.Data.gap1_00,
  G5P1Spec.Data.hornerInnerFwd_00, G5P1Spec.Data.hornerInnerFwd_01, G5P1Spec.Data.hornerInnerFwd_02,
  G5P1Spec.Data.hornerInnerFwd_03, G5P1Spec.Data.hornerInnerFwd_04, G5P1Spec.Data.hornerInnerFwd_05,
  G5P1Spec.Data.hornerInnerFwd_06, G5P1Spec.Data.hornerInnerFwd_07, G5P1Spec.Data.hornerInnerFwd_08,
  G5P1Spec.Data.hornerOuterFwd_00, G5P1Spec.Data.hornerOuterFwd_01, G5P1Spec.Data.hornerOuterFwd_02,
  G5P1Spec.Data.hornerOuterFwd_03, G5P1Spec.Data.hornerOuterFwd_04, G5P1Spec.Data.hornerOuterFwd_05,
  G5P1Spec.Data.hornerOuterFwd_06, G5P1Spec.Data.hornerOuterFwd_07, G5P1Spec.Data.hornerOuterFwd_08,
  G5P1Spec.Data.hornerOuterFwd_09, G5P1Spec.Data.hornerOuterFwd_10, G5P1Spec.Data.hornerOuterFwd_11,
  G5P1Spec.Data.hornerOuterFwd_12, G5P1Spec.Data.hornerOuterFwd_13, G5P1Spec.Data.hornerOuterFwd_14,
  G5P1Spec.Data.hornerOuterFwd_15, G5P1Spec.Data.hornerOuterFwd_16, G5P1Spec.Data.hornerOuterFwd_17,
  G5P1Spec.Data.hornerOuterFwd_18, G5P1Spec.Data.hornerOuterFwd_19, G5P1Spec.Data.hornerOuterFwd_20,
  G5P1Spec.Data.hornerOuterFwd_21, G5P1Spec.Data.hornerOuterFwd_22, G5P1Spec.Data.hornerOuterFwd_23,
  G5P1Spec.Data.hornerOuterFwd_24, G5P1Spec.Data.hornerOuterFwd_25, G5P1Spec.Data.hornerOuterFwd_26,
  G5P1Spec.Data.hornerOuterFwd_27, G5P1Spec.Data.hornerOuterFwd_28, G5P1Spec.Data.hornerOuterFwd_29,
  G5P1Spec.Data.hornerOuterFwd_30, G5P1Spec.Data.hornerOuterFwd_31, G5P1Spec.Data.hornerOuterFwd_32,
  G5P1Spec.Data.hornerOuterFwd_33, G5P1Spec.Data.guardRestore_00, G5P1Spec.Data.guardRestore_01,
  G5P1Spec.Data.guardRestore_02, G5P1Spec.Data.guardRestore_03, G5P1Spec.Data.guardRestore_04,
  G5P1Spec.Data.guardRestore_05, G5P1Spec.Data.guardRestore_06, G5P1Spec.Data.guardRestore_07,
  G5P1Spec.Data.guardRestore_08, G5P1Spec.Data.guardRestore_09, G5P1Spec.Data.guardRestore_10,
  G5P1Spec.Data.guardRestore_11, G5P1Spec.Data.guardRestore_12, G5P1Spec.Data.guardRestore_13,
  G5P1Spec.Data.guardRestore_14, G5P1Spec.Data.guardRestore_15, G5P1Spec.Data.guardRestore_16,
  G5P1Spec.Data.guardRestore_17, G5P1Spec.Data.guardRestore_18, G5P1Spec.Data.guardRestore_19,
  G5P1Spec.Data.guardRestore_20, G5P1Spec.Data.bUnconj_00, G5P1Spec.Data.hornerInnerRev_00,
  G5P1Spec.Data.hornerInnerRev_01, G5P1Spec.Data.hornerInnerRev_02, G5P1Spec.Data.hornerInnerRev_03,
  G5P1Spec.Data.hornerInnerRev_04, G5P1Spec.Data.hornerInnerRev_05, G5P1Spec.Data.hornerInnerRev_06,
  G5P1Spec.Data.hornerInnerRev_07, G5P1Spec.Data.hornerInnerRev_08, G5P1Spec.Data.barrelRev_00,
  G5P1Spec.Data.barrelRev_01, G5P1Spec.Data.gap2_00, G5P1Spec.Data.unlookup_00, G5P1Spec.Data.jointWalk_00,
  G5P1Spec.Data.jointWalk_01, G5P1Spec.Data.jointWalk_02, G5P1Spec.Data.jointWalk_03,
  G5P1Spec.Data.jointWalk_04, G5P1Spec.Data.jointWalk_05, G5P1Spec.Data.jointWalk_06,
  G5P1Spec.Data.jointWalk_07, G5P1Spec.Data.jointWalk_08, G5P1Spec.Data.jointWalk_09,
  G5P1Spec.Data.jointWalk_10, G5P1Spec.Data.jointWalk_11, G5P1Spec.Data.jointWalk_12,
  G5P1Spec.Data.jointWalk_13, G5P1Spec.Data.jointWalk_14, G5P1Spec.Data.jointWalk_15,
  G5P1Spec.Data.jointWalk_16, G5P1Spec.Data.jointWalk_17, G5P1Spec.Data.jointWalk_18,
  G5P1Spec.Data.jointWalk_19, G5P1Spec.Data.jointWalk_20, G5P1Spec.Data.jointWalk_21,
  G5P1Spec.Data.jointWalk_22, G5P1Spec.Data.jointWalk_23, G5P1Spec.Data.jointWalk_24,
  G5P1Spec.Data.jointWalk_25, G5P1Spec.Data.jointWalk_26, G5P1Spec.Data.jointWalk_27,
  G5P1Spec.Data.jointWalk_28, G5P1Spec.Data.jointWalk_29, G5P1Spec.Data.jointWalk_30,
  G5P1Spec.Data.jointWalk_31, G5P2Spec.Data.frontendURev_00]

theorem c0_chunks : chunksC0.flatten = G5P1Spec.Data.bAddC0 := by
  simp only [chunksC0, G5P1Spec.Data.bAddC0, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem body_chunks :
    G5P2Spec.body = chunksPre.flatten ++ (G5P1Spec.Data.bAddC0 ++ chunksRest.flatten) := by
  simp only [chunksPre, chunksRest, G5P2Spec.body, G5P2Spec.pre, G5P2Spec.post, G5P2Spec.walkLoad,
    G5P1Spec.sliceC, G5P1Spec.sliceB, G5P1Spec.sliceA,
    G5P2Spec.Data.bAddY, G5P2Spec.Data.frontendUFwd, G5P2Spec.Data.gap0, G5P2Spec.Data.walkLoad0,
    G5P2Spec.Data.walkLoad1, G5P2Spec.Data.walkLoad2, G5P2Spec.Data.walkLoad3,
    G5P2Spec.Data.frontendURev, G5P1Spec.Data.barrelFwd, G5P1Spec.Data.gap1,
    G5P1Spec.Data.hornerInnerFwd, G5P1Spec.Data.hornerOuterFwd, G5P1Spec.Data.guardRestore,
    G5P1Spec.Data.bUnconj, G5P1Spec.Data.hornerInnerRev, G5P1Spec.Data.barrelRev,
    G5P1Spec.Data.gap2, G5P1Spec.Data.unlookup, G5P1Spec.Data.jointWalk,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

set_option maxRecDepth 1000000 in
theorem body_varBound : varBound G5P2Spec.body = 136 := by decide +kernel

end A2BTProof
