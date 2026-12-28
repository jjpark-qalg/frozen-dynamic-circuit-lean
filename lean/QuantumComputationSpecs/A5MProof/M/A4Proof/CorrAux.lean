/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The circuit body on an arbitrary disjoint placement.

Assembly (the body is never unfolded; no new kernel computation):
* `wf_body` — `wfG N body`, from the per-segment facts (`G5P1Proof.wf_sliceC`, `G5P2Proof.wf_*`; the
  same `simp only` as inside the `G5P2Spec.Close.body_closed`).
* `cleanOn_placed` — the renamed program `mapWires (placeFun rD rA) (translateG body)` realizes the
  classical map of the RENAMED list cleanly on the inputs with zero work wires: R1
  (`translateG_ren`) + R2 (`wf_ren`) + `chain_VF` at `n` wires + no incoming debt (`scan_ren`,
  `G5P2Proof.scan_body`, `extDebt_eq_noDebt`) + validity transported by R3 (`VF_ren`) from the
  fixed-placement run theorem `A2BTSpec.Full.full_run` (proof module `A2BTProof.Full`) through
  `A2BTProof.eq_inp` (which uses the `hcover` of the 108 wires — on the 108-wire side only).
* `run_placed` — on such an input the pulled-back output is `inp y (b + zC y)`.
* `closes_placed` — hence the work wires end 0 and the target register is permuted by
  `equalTableAddPerm zC` (`anc_of_pull`, `idx_of_pull`: stated for an arbitrary bit assignment, so
  that the kernel does not unfold the run of the 38,376-instruction body; measured: the same step
  inlined on `brun (bodyAt …) β` cost 23–32 s and 7.77 GB of kernel type checking).
* `frame_placed` — BYSTANDER wires: a wire outside `rD` and `rA` keeps its bit (`brun_out` with
  `A4Spec.place_range`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A4Spec.Defs
public import QuantumComputationSpecs.A5MSpec.M.A4Spec.Fixed
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Full
public import QuantumComputationSpecs.A5MSpec.M.A4Proof.RenSyn

@[expose] public section

open Operator QProg

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace A4Proof

open LP1Spec G5P1Spec G5P2Spec
open A2BTSpec (zC inp)
open QuantumComputation.Specs
open G3Lift (placeFun mapWires pull)

theorem wf_body : wfG N body = true := by
  simp only [body, G5P2Spec.pre, G5P2Spec.post, walkLoad, G5P1Proof.wfG_append,
    G5P2Proof.wf_bAddY, G5P2Proof.wf_frontendUFwd, G5P2Proof.wf_gap0, G5P2Proof.wf_walkLoad0,
    G5P2Proof.wf_walkLoad1, G5P2Proof.wf_walkLoad2, G5P2Proof.wf_walkLoad3,
    G5P2Proof.wf_frontendURev, G5P1Proof.wf_sliceC, Bool.and_self]

section Placed
variable {n : ℕ} (rD : QRegister 50 n) (rA : QRegister 58 n)

/-- the circuit body with its wires renamed along the placement -/
def bodyAt : List GInstr := body.map (renG (placeFun rD rA))

/-- zero work wires on the placement = zero work wires of the pulled-back 108-wire input -/
theorem pull_anc_zero (β : BitAssignment n) (hβ : ∀ j, β (rA j) = 0) (j : Fin 58) :
    pull (placeFun rD rA) β (A2BTSpec.rAnc j) = 0 := by
  simp only [pull]
  rw [A4Spec.place_rAnc]
  exact hβ j

theorem localIdx_pull (γ : BitAssignment n) :
    localIdx rD γ = localIdx A2BTSpec.rData (pull (placeFun rD rA) γ) := by
  have h : (fun i ↦ γ (rD i)) = (fun i ↦ pull (placeFun rD rA) γ (A2BTSpec.rData i)) :=
    funext fun i ↦ by simp only [pull]; rw [A4Spec.place_rData]
  exact congrArg (basisBits 50).symm h

/-- work wires of a bit assignment whose pull-back is an `inp` are 0.  (Stated for an arbitrary
bit assignment `γ`, so that the kernel never has to unfold the run of the body.) -/
theorem anc_of_pull (γ : BitAssignment n) (y b : ℕ)
    (e : pull (placeFun rD rA) γ = inp y b) (j : Fin 58) : γ (rA j) = 0 := by
  have h := congrFun e (A2BTSpec.rAnc j)
  simp only [pull] at h
  rw [A4Spec.place_rAnc] at h
  rw [h]
  exact A2BTSpec.inp_rAnc _ _ j

/-- the target register of the placement is permuted by `equalTableAddPerm zC` when the pull-backs
are `inp y b` and `inp y (b + zC y)`.  (Arbitrary `β`, `γ`, as above.) -/
theorem idx_of_pull (β γ : BitAssignment n) (y b : Fin (2 ^ 25))
    (e0 : pull (placeFun rD rA) β = inp y.val b.val)
    (e1 : pull (placeFun rD rA) γ = inp y.val (b + zC y).val) :
    localIdx rD γ = equalTableAddPerm zC (localIdx rD β) := by
  rw [localIdx_pull rD rA γ, localIdx_pull rD rA β, e1, e0, A2BTProof.localIdx_inp,
    A2BTProof.localIdx_inp, A2BTProof.equalTableAddPerm_symm]

/-- **Clean realization on every disjoint placement** (zero work wires). -/
theorem cleanOn_placed (hdisj : rD.DisjointWires rA) :
    RealizesCleanOn (mapWires (placeFun rD rA) (translateG (n := N) body))
      (fun β ↦ ∀ j, β (rA j) = 0) (G5P1Proof.brun (bodyAt rD rA)) (wrG (bodyAt rD rA)) := by
  have hw := G3Lift.placeFun_injective rD rA hdisj
  rw [translateG_ren hw body wf_body]
  have h := chain_VF (bodyAt rD rA) outZero (fun β ↦ ∀ j, β (rA j) = 0)
    (wf_ren hw body wf_body) (by
      intro β hβ
      apply VF_ren hw body β wf_body
      rw [A2BTProof.eq_inp _ (pull_anc_zero rD rA β hβ)]
      exact G5P1Proof.validG_VF body outZero _ (A2BTSpec.Full.full_run _ _).1)
  rw [outDebt_zero, G5P2Proof.extDebt_eq_noDebt (bodyAt rD rA)
    ((scan_ren (placeFun rD rA) body 0).trans G5P2Proof.scan_body)] at h
  exact h

/-- **The run on every disjoint placement.**  With zero work wires, the pulled-back input is
`inp y b` and the pulled-back output is `inp y (b + zC y)`. -/
theorem run_placed (hdisj : rD.DisjointWires rA) (β : BitAssignment n)
    (hβ : ∀ j, β (rA j) = 0) :
    ∃ y b : Fin (2 ^ 25), pull (placeFun rD rA) β = inp y.val b.val ∧
      pull (placeFun rD rA) (G5P1Proof.brun (bodyAt rD rA) β) = inp y.val (b + zC y).val := by
  have hw := G3Lift.placeFun_injective rD rA hdisj
  have e0 := A2BTProof.eq_inp _ (pull_anc_zero rD rA β hβ)
  generalize (splitEqualBasisEquiv 25
    (localIdx A2BTSpec.rData (pull (placeFun rD rA) β))).1 = y at e0
  generalize (splitEqualBasisEquiv 25
    (localIdx A2BTSpec.rData (pull (placeFun rD rA) β))).2 = b at e0
  refine ⟨y, b, e0, ?_⟩
  rw [bodyAt, pull_brun hw body β wf_body, e0, ← G5P1Proof.runG_eq,
    (A2BTSpec.Full.full_run y b).2, Fin.val_add]

/-- **Bystander wires.**  A wire that is neither a wire of `rD` nor a wire of `rA` keeps its bit
(no premise on the input, no premise on `n`). -/
theorem frame_placed (β : BitAssignment n) (x : Wire n) (hxD : ∀ i, rD i ≠ x)
    (hxA : ∀ j, rA j ≠ x) : G5P1Proof.brun (bodyAt rD rA) β x = β x := by
  refine brun_out (placeFun rD rA) body β wf_body x fun q hq ↦ ?_
  rcases A4Spec.place_range rD rA q with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact hxD i (hi.trans hq)
  · exact hxA j (hj.trans hq)

/-- **Work wires and target register.**  With zero work wires on the placement: the work wires end
0 and the target register is permuted by `equalTableAddPerm zC`. -/
theorem closes_placed (hdisj : rD.DisjointWires rA) (β : BitAssignment n)
    (hβ : ∀ j, β (rA j) = 0) :
    (∀ j, G5P1Proof.brun (bodyAt rD rA) β (rA j) = 0) ∧
      localIdx rD (G5P1Proof.brun (bodyAt rD rA) β) = equalTableAddPerm zC (localIdx rD β) := by
  obtain ⟨y, b, e0, e1⟩ := run_placed rD rA hdisj β hβ
  exact ⟨anc_of_pull rD rA _ _ _ e1, idx_of_pull rD rA β _ y b e0 e1⟩

end Placed

end A4Proof
