/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Well-formedness (`wfG N`) of the bound circuit data, one kernel `decide` per data segment (pieces
kept small for memory), then the slices by `List.all_append`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Slices

@[expose] public section

namespace G5P1Proof

open LP1Spec G5P1Spec Data

theorem wfG_append (n : ℕ) (a b : List GInstr) : wfG n (a ++ b) = (wfG n a && wfG n b) := by
  simp [wfG, List.all_append]

theorem wf_bAddC0 : wfG N bAddC0 = true := by decide +kernel

theorem wf_barrelFwd : wfG N barrelFwd = true := by decide +kernel

theorem wf_gap1 : wfG N gap1 = true := by decide +kernel

theorem wf_hornerInnerFwd : wfG N hornerInnerFwd = true := by decide +kernel

theorem wf_hornerOuterFwd : wfG N hornerOuterFwd = true := by decide +kernel

theorem wf_guardRestore : wfG N guardRestore = true := by decide +kernel

theorem wf_bUnconj : wfG N bUnconj = true := by decide +kernel

theorem wf_hornerInnerRev : wfG N hornerInnerRev = true := by decide +kernel

theorem wf_barrelRev : wfG N barrelRev = true := by decide +kernel

theorem wf_gap2 : wfG N gap2 = true := by decide +kernel

theorem wf_unlookup : wfG N unlookup = true := by decide +kernel

theorem wf_jointWalk : wfG N jointWalk = true := by decide +kernel

theorem wf_sliceA : wfG N sliceA = true := by
  simp only [sliceA, wfG_append, wf_unlookup, wf_jointWalk, Bool.and_self]

theorem wf_sliceB : wfG N sliceB = true := by
  simp only [sliceB, wfG_append, wf_guardRestore, wf_bUnconj, wf_hornerInnerRev, wf_barrelRev,
    wf_gap2, wf_sliceA, Bool.and_self]

theorem wf_sliceC : wfG N sliceC = true := by
  simp only [sliceC, wfG_append, wf_bAddC0, wf_barrelFwd, wf_gap1, wf_hornerInnerFwd,
    wf_hornerOuterFwd, wf_sliceB, Bool.and_self]

end G5P1Proof

#print axioms G5P1Proof.wf_jointWalk
#print axioms G5P1Proof.wf_sliceA
#print axioms G5P1Proof.wf_sliceB
#print axioms G5P1Proof.wf_sliceC
