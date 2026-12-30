/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The chain rule `chain_meas` (Theorem 1 of the paper) under its main name, with two worked lists.

* `chain_meas` has the statement of `chain_meas_core` (`A5MSpec/M/G5P1Proof/Core.lean`) and is proved
  by it.  The benchmark solution uses `chain_meas_core`; this file is not part of the solution.
* `lA`, `lA_valid`: the list of Figure 1 of the paper, whose correction is applied in a later block.
* `cex_*`: the list `X w0 ; HMR wa 1 ; X w0`, on which an earlier block-level statement of ours is false
  (`A5MExtra/M/facts_g5walka/Final.lean`).  It satisfies the premises of `chain_meas`, and reading the
  debt on the output state is shown to be invalid.
-/
import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Sim
import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Core

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5P1Spec.Chain

open LP1Spec G5P1Spec

/-! ## Main theorem ① -/

/-- **Generalised chain theorem with measurement-time debts.**  For any well-formed extended kmx
list `l`, output reading `out` and set `S` of inputs on which the simulator reports a valid run
whose open residuals are read by `out` on the output, the translated program realizes the
classical map `runG l` with incoming debt `extDebt l` (the repayments of earlier records) and
outgoing debt `outDebt l out`, and `runG l` is injective on `S`. -/
theorem chain_meas {n : ℕ} (l : List GInstr) (out : ℕ → BitAssignment n → ZMod 2)
    (S : BitAssignment n → Prop) (hwf : wfG n l = true)
    (hS : ∀ β, S β → validG l out β = true) :
    RealizesWithDebt (translateG (n := n) l) S (runG l) (wrG l) (extDebt l) (outDebt l out) ∧
      (∀ β β', S β → S β' → runG l β = runG l β' → β = β') :=
  G5P1Proof.chain_meas_core l out S hwf hS

/-! ## The refuted list satisfies the premises and gets the right debt

Wires `w0 = 0`, `wa = 1`, `w2 = 2` in the
108-wire numbering of the circuit, list `[X w0, HMR 1 wa, X w0]`, record function `rec = β w0 * β w2`, valid
inputs `SE β ↔ β wa = (β w0 + 1) * β w2`, sample inputs `e1 = (w0 = 1)`, `e2 = (w0 = 1, w2 = 1)`.
All proved below without `sorry`. -/

/-- the counterexample list (kmx `X q0 ; HMR q1 b1 ; X q0`) -/
def lE : List GInstr := [.base (.x 0), .base (.hmr 1 1), .base (.x 0)]

/-- the counterexample record function -/
def recE : ℕ → BitAssignment 108 → ZMod 2 := fun _ β ↦ getW β 0 * getW β 2

/-- the counterexample valid inputs -/
def SE (β : BitAssignment 108) : Prop := getW β 1 = (getW β 0 + 1) * getW β 2

/-- the output reading of the open record `b1` (the measured value seen from the output state) -/
def outE : ℕ → BitAssignment 108 → ZMod 2 := fun v γ ↦ if v = 1 then (getW γ 0 + 1) * getW γ 2 else 0

/-- the state at the HMR (after the first `X w0`) -/
def preE (β : BitAssignment 108) : BitAssignment 108 := runG [.base (.x 0)] β

theorem zmod2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  rw [add_assoc]; exact (add_eq_left).2 (by decide)

/-- simp set that evaluates the array simulator on symbolic inputs -/
theorem getD_ofFn108 (β : BitAssignment 108) (k : ℕ) (hk : k < 108) :
    (Array.ofFn β).getD k 0 = getW β k := by
  simp [Array.getD, hk, getW]

theorem runG_lE (β : BitAssignment 108) :
    getW (runG lE β) 0 = getW β 0 ∧ getW (runG lE β) 2 = getW β 2 := by
  simp [runG, SimSt.bits, simG, lE, SimSt.step, SimSt.init, SimSt.bit, getW, Array.getD,
    Array.getElem_setIfInBounds, zmod2_add_one_add_one]

/-- the residual of `b1` is the value of `wa` at the HMR, i.e. `β wa` -/
theorem res_lE (β : BitAssignment 108) : (simG lE β).res.getD 1 0 = getW β 1 := by
  simp [simG, lE, SimSt.step, SimSt.init, SimSt.bit, getW, Array.getD, varBound, hmrVars,
    condVars, Array.getElem_setIfInBounds]

theorem ok_lE (β : BitAssignment 108) : (simG lE β).ok = true := by
  simp [simG, lE, SimSt.step, SimSt.init, varBound, hmrVars, condVars, Array.getD]

theorem hmrVars_lE : hmrVars lE = [1] := rfl

/-- **(premise 1)** well-formedness on 108 wires -/
theorem cex_wf : wfG 108 lE = true := by decide

/-- **(premise 2)** every counterexample input is valid for the output reading `outE` -/
theorem cex_valid : ∀ β, SE β → validG lE outE β = true := by
  intro β hβ
  have h1 := runG_lE β
  simp only [runG] at h1
  simp only [validG, hmrVars_lE, ok_lE, res_lE, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, decide_eq_true_eq, outE, if_true, h1.1, h1.2]
  exact hβ

/-- **The counterexample satisfies the premises of `chain_meas`.** -/
theorem cex_premises : wfG 108 lE = true ∧ ∀ β, SE β → validG lE outE β = true :=
  ⟨cex_wf, cex_valid⟩

theorem preE_bits (β : BitAssignment 108) :
    getW (preE β) 0 = getW β 0 + 1 ∧ getW (preE β) 1 = getW β 1 ∧ getW (preE β) 2 = getW β 2 := by
  simp [preE, runG, SimSt.bits, simG, SimSt.step, SimSt.init, SimSt.bit, getW, Array.getD,
    Array.getElem_setIfInBounds]

/-- the measurement-time value: `rec` on the state at the HMR equals the measured wire there -/
theorem cex_rec_meas_time (β : BitAssignment 108) (hβ : SE β) :
    recE 1 (preE β) = getW (preE β) 1 := by
  obtain ⟨h0, h1, h2⟩ := preE_bits β
  simp only [recE, h0, h1, h2]
  exact hβ.symm

/-- **The debt `chain_meas` produces is the correct measurement-time debt**:
`outDebt lE outE σ (runG lE β) = [σ b1 = 1] · rec(state at the HMR)` on every valid input. -/
theorem cex_debt_meas_time (σ : Store ℕ) (β : BitAssignment 108) (hβ : SE β) :
    outDebt lE outE σ (runG lE β) = if σ 1 = 1 then recE 1 (preE β) else 0 := by
  have h1 := runG_lE β
  rw [cex_rec_meas_time β hβ, (preE_bits β).2.1, hβ]
  simp [outDebt, hmrVars_lE, outE, h1.1, h1.2]

/-- two sample inputs -/
def e1 : BitAssignment 108 := fun i ↦ if i.val = 0 then 1 else 0
def e2 : BitAssignment 108 := fun i ↦ if i.val = 0 ∨ i.val = 2 then 1 else 0

theorem SE_e1 : SE e1 := by unfold SE; decide
theorem SE_e2 : SE e2 := by unfold SE; decide

/-- On `e2` the measured value of `wa` is `0` and the new debt is `0`; reading
`rec` on the **output** state gives `1` (the false debt of `chain_gen`). -/
theorem cex_e2 :
    getW (preE e2) 1 = 0 ∧ outDebt lE outE (fun _ ↦ 1) (runG lE e2) = 0 ∧
      recE 1 (runG lE e2) = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [cex_debt_meas_time _ _ SE_e2, cex_rec_meas_time _ SE_e2]; decide
  · decide

/-- On `e1` both readings are `0`. -/
theorem cex_e1 : outDebt lE outE (fun _ ↦ 1) (runG lE e1) = 0 ∧ recE 1 (runG lE e1) = 0 := by
  refine ⟨?_, by decide⟩
  rw [cex_debt_meas_time _ _ SE_e1, cex_rec_meas_time _ SE_e1]; decide

/-- The validity predicate is not trivial: with the output reading of `chain_gen`
(`rec` read on the output, `β w0 * β w2`) the input `e2` is **not** valid. -/
theorem cex_old_reading_invalid :
    validG lE (fun _ γ ↦ getW γ 0 * getW γ 2) e2 = false := by decide

/-! ## A second, different negated-control shape: the repayment under `X;…;X`

`HMR q1 b5 ; X q0 ; [if b5] CZ q0 q2 ; X q0` on inputs `β1 = (β0 + 1)·β2`: the record of `q1` is
repaid by a conditional `CZ` whose control `q0` is negated by the surrounding `X`s.  The residual
is `β1 + (β0 + 1)·β2 = 0`: valid with `outZero` (everything paid). -/

def lN : List GInstr := [.base (.hmr 1 5), .base (.x 0), .condCZ 0 2 5, .base (.x 0)]

def SN (β : BitAssignment 108) : Prop := getW β 1 = (getW β 0 + 1) * getW β 2

theorem lN_wf : wfG 108 lN = true := by decide

theorem lN_valid : ∀ β, SN β → validG lN outZero β = true := by
  intro β hβ
  have : (simG lN β).res.getD 5 0 = getW β 1 + (getW β 0 + 1) * getW β 2 := by
    simp [simG, lN, SimSt.step, SimSt.init, SimSt.pay, SimSt.bit, getW, Array.getD, varBound,
      hmrVars, condVars, Array.getElem_setIfInBounds]
  have hok : (simG lN β).ok = true := by
    simp [simG, lN, SimSt.step, SimSt.init, SimSt.pay, varBound, hmrVars, condVars, Array.getD,
      Array.getElem_setIfInBounds]
  simp only [validG, outZero]
  rw [hok, show hmrVars lN = [5] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, decide_eq_true_eq, this]
  rw [hβ]
  exact CharTwo.add_self_eq_zero _

/-- not every input is valid: `β1 = 1`, others `0` leaves the residual `1` -/
theorem lN_not_all : validG lN outZero (fun i : Fin 108 ↦ if i.val = 1 then 1 else 0) = false := by
  decide

/-! ## A third shape: a negated-control clean AND whose deferred erasure is repaid later

`X q0 ; R q3 ; CCX q0 q2 q3 ; X q0 ; HMR q3 b7 ; X q0 ; [if b7] CZ q0 q2 ; X q0` on inputs with
`q3 = 0`: the AND of `¬q0` and `q2` is measured into `b7` and repaid under the same negation. -/

def lA : List GInstr :=
  [.base (.x 0), .base (.r 3), .base (.ccx 0 2 3), .base (.x 0), .base (.hmr 3 7),
   .base (.x 0), .condCZ 0 2 7, .base (.x 0)]

def SA (β : BitAssignment 108) : Prop := getW β 3 = 0

theorem lA_wf : wfG 108 lA = true := by decide

theorem lA_valid : ∀ β, SA β → validG lA outZero β = true := by
  intro β hβ
  have hβ' : β 3 = 0 := by simpa [SA, getW] using hβ
  have hres : (simG lA β).res.getD 7 0 =
      getW β 3 + (getW β 0 + 1) * getW β 2 + (getW β 0 + 1) * getW β 2 := by
    simp [simG, lA, SimSt.step, SimSt.init, SimSt.pay, SimSt.bit, getW, Array.getD, varBound,
      hmrVars, condVars, Array.getElem_setIfInBounds, zmod2_add_one_add_one]
  have hok : (simG lA β).ok = true := by
    simp [simG, lA, SimSt.step, SimSt.init, SimSt.pay, SimSt.bit, getW, Array.getD, varBound,
      hmrVars, condVars, Array.getElem_setIfInBounds, hβ']
  simp only [validG, outZero]
  rw [hok, show hmrVars lA = [7] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, decide_eq_true_eq, hres]
  rw [hβ, zero_add]
  exact CharTwo.add_self_eq_zero _

end G5P1Spec.Chain

#print axioms G5P1Spec.Chain.chain_meas
