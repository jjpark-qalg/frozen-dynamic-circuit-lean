/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The action of `horner_outer_fwd` on the `b` register, for the additivity of `b`
(`Additive.lean`).

* `outer_run` — `brun hornerOuterFwd β = LP1FProof.D.g β` when the 27 block ancillas are 0 (the
  L-P1F theorems `run_valid`, `run_eq_g`, moved to the instruction list by `cd_run`);
* `outer_stage` — two runs that agree outside `b`: they still agree outside `b` after the block and
  the difference of the `b` values is unchanged.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddTools
public import QuantumComputationSpecs.A5MProof.M.LP1FProof.OuterProof
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.HornerOuterFwd

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof
open LP1Proof (Pc runL okL)
open LP1Proof.B1 (Cd toPc)
open LP1ESpec (wq formBit)
open LP1FSpec.Outer (cols tgtQ ancQ)
open LP1FProof (D.tW D.g D.valid D.addend D.colSum)
open LP1FProof.OuterP (outerCodes)

/-! The instruction list is compared with the code list chunk by chunk: one kernel
comparison of the whole list took 5.4 GB, most of it for unfolding the 34-fold append
`hornerOuterFwd` (measured: its `length` alone 4.5 GB). -/

open LP1FProof.OuterP in
/-- codes `oc0 … oc4` -/
def ocA : List Cd := oc0 ++ oc1 ++ oc2 ++ oc3 ++ oc4
open LP1FProof.OuterP in
/-- codes `oc5 … oc9` -/
def ocB : List Cd := oc5 ++ oc6 ++ oc7 ++ oc8 ++ oc9
open LP1FProof.OuterP in
/-- codes `oc10 … oc14` -/
def ocC : List Cd := oc10 ++ oc11 ++ oc12 ++ oc13 ++ oc14
open LP1FProof.OuterP in
/-- codes `oc15 … oc19` -/
def ocD : List Cd := oc15 ++ oc16 ++ oc17 ++ oc18 ++ oc19

/-- the 34 literal chunks of `horner_outer_fwd` -/
def outerChunks : List (List GInstr) := [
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
  G5P1Spec.Data.hornerOuterFwd_33]

theorem outer_chunks : G5P1Spec.Data.hornerOuterFwd = outerChunks.flatten := by
  simp only [outerChunks, G5P1Spec.Data.hornerOuterFwd, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

/-- is `R` the concatenation of the chunks `cs`?  (compared chunk by chunk) -/
def pcs : List (List GInstr) → List GInstr → Bool
  | [], R => R.isEmpty
  | c :: cs, R => decide (R.take c.length = c) && pcs cs (R.drop c.length)

theorem pcs_sound : ∀ (cs : List (List GInstr)) (R : List GInstr), pcs cs R = true → cs.flatten = R
  | [], R, h => by
      simp only [pcs, List.isEmpty_iff] at h
      rw [h]
      rfl
  | c :: cs, R, h => by
      simp only [pcs, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.flatten_cons, pcs_sound cs _ h.2]
      have h2 := List.take_append_drop c.length R
      rw [h.1] at h2
      exact h2

set_option maxRecDepth 1000000 in
theorem od : pcs outerChunks ((ocA ++ (ocB ++ (ocC ++ ocD))).flatMap cdG) = true := by decide +kernel

theorem outer_data : G5P1Spec.Data.hornerOuterFwd = outerCodes.flatMap cdG := by
  have e : outerCodes = ocA ++ (ocB ++ (ocC ++ ocD)) := by
    simp only [outerCodes, ocA, ocB, ocC, ocD, List.append_assoc]
  rw [e, outer_chunks]
  exact pcs_sound _ _ od

set_option maxRecDepth 1000000 in
theorem outer_wf : outerCodes.all wfCd = true := by decide +kernel

/-- **the classical run of `horner_outer_fwd` is the data function `g`** when the block
ancillas are 0 -/
theorem outer_run (β : BitAssignment 108) (hv : D.valid β) :
    brun G5P1Spec.Data.hornerOuterFwd β = D.g β := by
  rw [outer_data, cd_run _ _ outerCodes outer_wf β (LP1FProof.OuterP.run_valid β hv).1]
  exact LP1FProof.OuterP.run_eq_g β hv

/-- the three guard bits below `b` (wires 75, 77, 82) -/
def tl (β : BitAssignment 108) : ℕ :=
  (β ⟨75, by omega⟩).val + 2 * (β ⟨77, by omega⟩).val + 4 * (β ⟨82, by omega⟩).val

theorem tW_0 : D.tW (0 : Fin 28) = (⟨75, by omega⟩ : Fin 108) := by decide
theorem tW_1 : D.tW (Fin.succ (0 : Fin 27)) = (⟨77, by omega⟩ : Fin 108) := by decide
theorem tW_2 : D.tW (Fin.succ (Fin.succ (0 : Fin 26))) = (⟨82, by omega⟩ : Fin 108) := by decide
theorem tW_b : ∀ i : Fin 25, D.tW i.succ.succ.succ = bw i := by decide

/-- the 28-bit target register is the guard bits followed by `b` -/
theorem regVal_tW (β : BitAssignment 108) : regVal D.tW β = tl β + 8 * bv β := by
  unfold regVal
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [tW_0, tW_1, tW_2, tW_b, Fin.val_succ, Fin.val_zero]
  unfold bv tl
  rw [Finset.mul_sum]
  have e : ∀ i : Fin 25, (β (bw i)).val * 2 ^ ((i : ℕ) + 1 + 1 + 1) = 8 * ((β (bw i)).val * 2 ^ (i : ℕ)) :=
    fun i ↦ by ring
  simp only [e]
  ring

theorem tl_lt (β : BitAssignment 108) : tl β < 8 := by
  unfold tl
  have h1 := ZMod.val_lt (β ⟨75, by omega⟩)
  have h2 := ZMod.val_lt (β ⟨77, by omega⟩)
  have h3 := ZMod.val_lt (β ⟨82, by omega⟩)
  omega

theorem formsOffB : (cols.all fun c ↦ c.2.all fun f ↦ f.1.all fun q ↦ !inB (q % 108)) = true := by
  decide

theorem forms_congr {β β' : BitAssignment 108} (h : OffB β β') :
    ∀ cs : List (ℕ × List (List ℕ × Bool)),
      (cs.all fun c ↦ c.2.all fun f ↦ f.1.all fun q ↦ !inB (q % 108)) = true →
      (cs.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum) =
        (cs.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β' f).val).sum) := by
  intro cs h1
  rw [List.all_eq_true] at h1
  refine List.map_congr_left fun c hc ↦ ?_
  have h2 := h1 c hc
  rw [List.all_eq_true] at h2
  have e : (c.2.map fun f ↦ (formBit β f).val) = (c.2.map fun f ↦ (formBit β' f).val) := by
    refine List.map_congr_left fun f hf ↦ ?_
    have h3 := h2 f hf
    rw [List.all_eq_true] at h3
    have e2 : (f.1.map fun q ↦ β (wq q)) = (f.1.map fun q ↦ β' (wq q)) := by
      refine List.map_congr_left fun q hq ↦ h (wq q) ?_
      have := h3 q hq
      rw [Bool.not_eq_true'] at this
      exact this
    unfold formBit
    rw [e2]
  rw [e]

theorem addend_congr {β β' : BitAssignment 108} (h : OffB β β') : D.addend β = D.addend β' := by
  unfold D.addend D.colSum
  rw [forms_congr h cols formsOffB]

theorem bits3 : ∀ a b c a' b' c' : ZMod 2,
    a.val + 2 * b.val + 4 * c.val = a'.val + 2 * b'.val + 4 * c'.val → a = a' ∧ b = b' ∧ c = c' := by
  decide

theorem off_tgt : ∀ w : Fin 108, inB w.val = false → w.val ≠ 75 → w.val ≠ 77 → w.val ≠ 82 →
    w.val ∉ tgtQ := by decide

/-- the value written by the block -/
def ov (β : BitAssignment 108) : ℕ := (regVal D.tW β + D.addend β) % 2 ^ 28

theorem g_split (β : BitAssignment 108) : tl (D.g β) + 8 * bv (D.g β) = ov β := by
  rw [← regVal_tW]
  unfold D.g
  rw [LP1EProof.RegW.regVal_regWrite D.tW LP1FProof.OuterI.tW_inj]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))

theorem outer_stage (β β' : BitAssignment 108) (h : OffB β β') (hv : D.valid β) (hv' : D.valid β') :
    OffB (brun G5P1Spec.Data.hornerOuterFwd β) (brun G5P1Spec.Data.hornerOuterFwd β') ∧
      bq (brun G5P1Spec.Data.hornerOuterFwd β) - bq (brun G5P1Spec.Data.hornerOuterFwd β') =
        bq β - bq β' := by
  rw [outer_run β hv, outer_run β' hv']
  have ea : D.addend β' = D.addend β := (addend_congr h).symm
  have et : tl β' = tl β := by
    unfold tl
    rw [h ⟨75, by omega⟩ rfl, h ⟨77, by omega⟩ rfl, h ⟨82, by omega⟩ rfl]
  have s1 := g_split β
  have s2 := g_split β'
  unfold ov at s1 s2
  rw [regVal_tW] at s1 s2
  rw [ea, et] at s2
  have l1 := tl_lt (D.g β)
  have l2 := tl_lt (D.g β')
  have l0 := tl_lt β
  have b1 : bv (D.g β) = ((tl β + D.addend β) / 8 + bv β) % 2 ^ 25 := by omega
  have b2 : bv (D.g β') = ((tl β + D.addend β) / 8 + bv β') % 2 ^ 25 := by omega
  have t12 : tl (D.g β) = tl (D.g β') := by omega
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · unfold tl at t12
    obtain ⟨c1, c2, c3⟩ := bits3 _ _ _ _ _ _ t12
    by_cases e1 : w.val = 75
    · have : w = ⟨75, by omega⟩ := Fin.ext e1
      rw [this]; exact c1
    by_cases e2 : w.val = 77
    · have : w = ⟨77, by omega⟩ := Fin.ext e2
      rw [this]; exact c2
    by_cases e3 : w.val = 82
    · have : w = ⟨82, by omega⟩ := Fin.ext e3
      rw [this]; exact c3
    have ho := LP1FProof.OuterP.off_t w (off_tgt w hw e1 e2 e3)
    unfold D.g
    rw [LP1EProof.RegW.regWrite_off D.tW _ _ _ ho, LP1EProof.RegW.regWrite_off D.tW _ _ _ ho]
    exact h w hw
  · unfold bq
    rw [b1, b2, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add]
    ring

/-- the block ancillas are 0 when the tracked zero mask covers them -/
theorem valid_of_Z (Z : ℕ) (β : BitAssignment 108) (hz : ZInv Z β)
    (hc : (ancQ.all fun q ↦ Z.testBit (q % 108)) = true) : D.valid β := by
  intro q hq
  rw [List.all_eq_true] at hc
  exact hz (wq q) (hc q hq)

end A2BTProof
