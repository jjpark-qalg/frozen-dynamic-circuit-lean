/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Cid 279 bridge, proof of the main theorem of StatementB279 (same theorem name). The record theorem
`LP2Spec.M40.tight_cell` lives in LP2Proof/Spec.lean, which re-declares `LP2Spec.M40.AccurateOn` (a
copy of the statement file) and therefore cannot be imported next to the LP2Spec/Spec.lean. This
module imports the record's kernel checks (`Pf.blk279_00 … Pf.blk279_63`, LP2Proof/Tight/T0…T7) and
the record's soundness lemmas (`Pf.accurate_of_posCheck`, `Pf.posCheck_of_279`,
LP2Proof/Cell279.lean) unchanged, and repeats only the glue of LP2Proof/Spec.lean (`acc_of_279`,
`tight_cell`; proof text copied from there) against the `AccurateOn`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2Proof.Tight.T0
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T1
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T2
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T3
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T4
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T5
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T6
public import QuantumComputationSpecs.A5MProof.M.LP2Proof.Tight.T7
public import QuantumComputationSpecs.A5MSpec.M.LP2Spec.Spec

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.CG

open QuantumComputation.Specs

theorem acc_of_279 (lo : ℕ) (h1 : 4915201 ≤ lo) (h2 : lo + 1024 ≤ 4980737)
    (h : ∀ j, j < 1024 → Pf.posCheck279 (lo + j) = true) : AccurateOn lo (lo + 1023) := by
  intro y hl hh
  exact Pf.accurate_of_posCheck lo 1024 (by omega) (Pf.posCheck_of_279 lo 1024 h1 h2 h) y hl
    (by push_cast; omega)

/-- cid 279 (row 65, m = 4, w = 16): |Y| ∈ [4915201, 4980736], 65536 magnitudes. -/
theorem cell279 : AccurateOn 4915201 4980736 := by
  have h := accurateOn_of_blocks 4915201 1024 64 (fun i hi => by
    interval_cases i
    · have h := acc_of_279 4915201 (by norm_num) (by norm_num) Pf.blk279_00
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4916225 (by norm_num) (by norm_num) Pf.blk279_01
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4917249 (by norm_num) (by norm_num) Pf.blk279_02
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4918273 (by norm_num) (by norm_num) Pf.blk279_03
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4919297 (by norm_num) (by norm_num) Pf.blk279_04
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4920321 (by norm_num) (by norm_num) Pf.blk279_05
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4921345 (by norm_num) (by norm_num) Pf.blk279_06
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4922369 (by norm_num) (by norm_num) Pf.blk279_07
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4923393 (by norm_num) (by norm_num) Pf.blk279_08
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4924417 (by norm_num) (by norm_num) Pf.blk279_09
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4925441 (by norm_num) (by norm_num) Pf.blk279_10
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4926465 (by norm_num) (by norm_num) Pf.blk279_11
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4927489 (by norm_num) (by norm_num) Pf.blk279_12
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4928513 (by norm_num) (by norm_num) Pf.blk279_13
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4929537 (by norm_num) (by norm_num) Pf.blk279_14
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4930561 (by norm_num) (by norm_num) Pf.blk279_15
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4931585 (by norm_num) (by norm_num) Pf.blk279_16
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4932609 (by norm_num) (by norm_num) Pf.blk279_17
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4933633 (by norm_num) (by norm_num) Pf.blk279_18
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4934657 (by norm_num) (by norm_num) Pf.blk279_19
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4935681 (by norm_num) (by norm_num) Pf.blk279_20
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4936705 (by norm_num) (by norm_num) Pf.blk279_21
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4937729 (by norm_num) (by norm_num) Pf.blk279_22
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4938753 (by norm_num) (by norm_num) Pf.blk279_23
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4939777 (by norm_num) (by norm_num) Pf.blk279_24
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4940801 (by norm_num) (by norm_num) Pf.blk279_25
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4941825 (by norm_num) (by norm_num) Pf.blk279_26
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4942849 (by norm_num) (by norm_num) Pf.blk279_27
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4943873 (by norm_num) (by norm_num) Pf.blk279_28
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4944897 (by norm_num) (by norm_num) Pf.blk279_29
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4945921 (by norm_num) (by norm_num) Pf.blk279_30
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4946945 (by norm_num) (by norm_num) Pf.blk279_31
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4947969 (by norm_num) (by norm_num) Pf.blk279_32
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4948993 (by norm_num) (by norm_num) Pf.blk279_33
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4950017 (by norm_num) (by norm_num) Pf.blk279_34
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4951041 (by norm_num) (by norm_num) Pf.blk279_35
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4952065 (by norm_num) (by norm_num) Pf.blk279_36
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4953089 (by norm_num) (by norm_num) Pf.blk279_37
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4954113 (by norm_num) (by norm_num) Pf.blk279_38
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4955137 (by norm_num) (by norm_num) Pf.blk279_39
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4956161 (by norm_num) (by norm_num) Pf.blk279_40
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4957185 (by norm_num) (by norm_num) Pf.blk279_41
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4958209 (by norm_num) (by norm_num) Pf.blk279_42
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4959233 (by norm_num) (by norm_num) Pf.blk279_43
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4960257 (by norm_num) (by norm_num) Pf.blk279_44
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4961281 (by norm_num) (by norm_num) Pf.blk279_45
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4962305 (by norm_num) (by norm_num) Pf.blk279_46
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4963329 (by norm_num) (by norm_num) Pf.blk279_47
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4964353 (by norm_num) (by norm_num) Pf.blk279_48
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4965377 (by norm_num) (by norm_num) Pf.blk279_49
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4966401 (by norm_num) (by norm_num) Pf.blk279_50
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4967425 (by norm_num) (by norm_num) Pf.blk279_51
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4968449 (by norm_num) (by norm_num) Pf.blk279_52
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4969473 (by norm_num) (by norm_num) Pf.blk279_53
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4970497 (by norm_num) (by norm_num) Pf.blk279_54
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4971521 (by norm_num) (by norm_num) Pf.blk279_55
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4972545 (by norm_num) (by norm_num) Pf.blk279_56
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4973569 (by norm_num) (by norm_num) Pf.blk279_57
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4974593 (by norm_num) (by norm_num) Pf.blk279_58
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4975617 (by norm_num) (by norm_num) Pf.blk279_59
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4976641 (by norm_num) (by norm_num) Pf.blk279_60
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4977665 (by norm_num) (by norm_num) Pf.blk279_61
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4978689 (by norm_num) (by norm_num) Pf.blk279_62
      norm_num at h ⊢; exact h
    · have h := acc_of_279 4979713 (by norm_num) (by norm_num) Pf.blk279_63
      norm_num at h ⊢; exact h
  )
  norm_num at h
  exact h


end LP2Spec.M40.CG

#print axioms LP2Spec.M40.CG.cell279
