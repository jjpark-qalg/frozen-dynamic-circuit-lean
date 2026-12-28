/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Renaming the qubit indices of an extended kmx instruction list along a wire map `w : Fin m → Fin n`,
and the transport of the FUNCTIONAL semantics (`G5P1Proof.brun`, `pre`, `VF`; `G5P1Proof/Func.lean`)
along the renaming. General lemmas: no instruction list of the circuit is imported or unfolded here,
and nothing depends on `n`, `m` or a placement.

* `renG w` — instruction with its qubit indices `q < m` replaced by `(w q).val` (store variables
  unchanged).
* R2 `wf_ren` — well-formedness is kept (injective `w`).
* R3 (functional form), for injective `w` and a well-formed list `l`: `pull_brun` (`pull w (brun
  (l.map (renG w)) β) = brun l (pull w β)`), `brun_out` (a wire outside the range of `w` — a
  BYSTANDER wire — keeps its bit), `pre_ren`, `VF_ren` (validity for the zero reading is
  transported).
* `hmrVars_ren`, `scan_ren` — the store side does not see the renaming.
* `chain_VF` — the chain theorem `G5P1Proof.chain_meas_core` with its validity hypothesis in the
  functional form `VF` (same proof text; the statement asks for the array form `validG`, and the
  folders have `validG → VF` only).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Core
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.Scan
public import QuantumComputationSpecs.A5MSpec.M.G3Lift.LiftB1

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace A4Proof

open LP1Spec LP1Proof G5P1Spec G5P1Proof G3Lift

variable {m n : ℕ}

/-! ## The renaming -/

/-- renamed qubit index (an index outside the `m` wires goes outside the `n` wires) -/
def renQ (w : Fin m → Fin n) (q : ℕ) : ℕ := if h : q < m then (w ⟨q, h⟩).val else n + q

def renK (w : Fin m → Fin n) : KInstr → KInstr
  | .r q => .r (renQ w q)
  | .ccx a b t => .ccx (renQ w a) (renQ w b) (renQ w t)
  | .cx c t => .cx (renQ w c) (renQ w t)
  | .x q => .x (renQ w q)
  | .z q => .z (renQ w q)
  | .cz a c => .cz (renQ w a) (renQ w c)
  | .hmr q v => .hmr (renQ w q) v
  | .czIf a c v => .czIf (renQ w a) (renQ w c) v

def renG (w : Fin m → Fin n) : GInstr → GInstr
  | .base i => .base (renK w i)
  | .condZ q v => .condZ (renQ w q) v
  | .condCZ a c v => .condCZ (renQ w a) (renQ w c) v

theorem renQ_lt (w : Fin m → Fin n) {q : ℕ} (hq : q < m) : renQ w q = (w ⟨q, hq⟩).val := by
  simp [renQ, hq]

theorem renQ_lt_n (w : Fin m → Fin n) {q : ℕ} (hq : q < m) : renQ w q < n := by
  rw [renQ_lt w hq]; exact (w _).isLt

theorem renQ_ne {w : Fin m → Fin n} (hw : Function.Injective w) {a b : ℕ} (ha : a < m)
    (hb : b < m) (h : a ≠ b) : renQ w a ≠ renQ w b := by
  rw [renQ_lt w ha, renQ_lt w hb]
  intro e
  exact h (congrArg Fin.val (hw (Fin.ext e)))

/-! ## Bits -/

theorem getW_ren (w : Fin m → Fin n) (β : BitAssignment n) {q : ℕ} (hq : q < m) :
    getW β (renQ w q) = getW (pull w β) q := by
  rw [renQ_lt w hq]
  simp only [getW, dif_pos hq, dif_pos (w ⟨q, hq⟩).isLt, pull, Fin.eta]

theorem pull_setW {w : Fin m → Fin n} (hw : Function.Injective w) (β : BitAssignment n) {q : ℕ}
    (hq : q < m) (x : ZMod 2) : pull w (setW β (renQ w q) x) = setW (pull w β) q x := by
  funext i
  rw [renQ_lt w hq]
  simp only [pull, setW]
  by_cases h : i.val = q
  · have e : i = ⟨q, hq⟩ := Fin.ext h
    subst e
    simp
  · have h' : (w i).val ≠ (w ⟨q, hq⟩).val := fun e ↦ h (congrArg Fin.val (hw (Fin.ext e)))
    rw [if_neg h', if_neg h]

/-- setting a renamed wire does not touch a wire outside the range of `w` -/
theorem setW_out (w : Fin m → Fin n) (β : BitAssignment n) {q : ℕ} (hq : q < m) (v : ZMod 2)
    (x : Fin n) (hx : ∀ i, w i ≠ x) : setW β (renQ w q) v x = β x := by
  rw [renQ_lt w hq]
  simp only [setW]
  rw [if_neg]
  intro e
  exact hx ⟨q, hq⟩ (Fin.ext e.symm)

/-! ## One instruction -/

theorem pull_bstep {w : Fin m → Fin n} (hw : Function.Injective w) (β : BitAssignment n)
    (i : GInstr) (hi : i.wellFormed m = true) :
    pull w (bstep β (renG w i)) = bstep (pull w β) i := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v⟩ | ⟨a, c, v⟩) | ⟨q, v⟩ | ⟨a, c, v⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi <;>
    simp only [renG, renK, bstep]
  · rw [pull_setW hw β (by omega), getW_ren w β (q := t) (by omega),
      getW_ren w β (q := a) (by omega), getW_ren w β (q := b) (by omega)]
  · rw [pull_setW hw β (by omega), getW_ren w β (q := t) (by omega),
      getW_ren w β (q := c) (by omega)]
  · rw [pull_setW hw β hi, getW_ren w β hi]
  · rw [pull_setW hw β hi]

theorem bstep_out (w : Fin m → Fin n) (β : BitAssignment n) (i : GInstr)
    (hi : i.wellFormed m = true) (x : Fin n) (hx : ∀ q, w q ≠ x) :
    bstep β (renG w i) x = β x := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v⟩ | ⟨a, c, v⟩) | ⟨q, v⟩ | ⟨a, c, v⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi <;>
    simp only [renG, renK, bstep]
  · exact setW_out w β (by omega) _ x hx
  · exact setW_out w β (by omega) _ x hx
  · exact setW_out w β hi _ x hx
  · exact setW_out w β hi _ x hx

theorem phv_ren (w : Fin m → Fin n) (β : BitAssignment n) (i : GInstr)
    (hi : i.wellFormed m = true) (v : ℕ) : phv β (renG w i) v = phv (pull w β) i v := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v'⟩ | ⟨a, c, v'⟩) | ⟨q, v'⟩ | ⟨a, c, v'⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi <;>
    simp only [renG, renK, phv]
  · rw [getW_ren w β (q := a) (by omega), getW_ren w β (q := c) (by omega)]
  · rw [getW_ren w β hi]
  · rw [getW_ren w β (q := a) (by omega), getW_ren w β (q := c) (by omega)]

theorem lok_ren (w : Fin m → Fin n) (β : BitAssignment n) (i : GInstr)
    (hi : i.wellFormed m = true) : lok β (renG w i) ↔ lok (pull w β) i := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v'⟩ | ⟨a, c, v'⟩) | ⟨q, v'⟩ | ⟨a, c, v'⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi <;>
    simp only [renG, renK, lok]
  · rw [getW_ren w β hi]

theorem writes_ren (w : Fin m → Fin n) (i : GInstr) (v : ℕ) :
    writes (renG w i) v = writes i v := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> rfl

/-- R2 for one instruction. -/
theorem wf_ren1 {w : Fin m → Fin n} (hw : Function.Injective w) (i : GInstr)
    (hi : i.wellFormed m = true) : (renG w i).wellFormed n = true := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v'⟩ | ⟨a, c, v'⟩) | ⟨q, v'⟩ | ⟨a, c, v'⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi
  · simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w hi]
  · have ha : a < m := by omega
    have hb : b < m := by omega
    have ht : t < m := by omega
    simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w ha, renQ_lt_n w hb,
      renQ_lt_n w ht, renQ_ne hw ha hb (by omega), renQ_ne hw ha ht (by omega),
      renQ_ne hw hb ht (by omega)]
  · have hc : c < m := by omega
    have ht : t < m := by omega
    simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w hc, renQ_lt_n w ht,
      renQ_ne hw hc ht (by omega)]
  · simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w hi]
  · simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w hi]
  · have ha : a < m := by omega
    have hc : c < m := by omega
    simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w ha, renQ_lt_n w hc,
      renQ_ne hw ha hc (by omega)]
  · simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w hi]
  · have ha : a < m := by omega
    have hc : c < m := by omega
    simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w ha, renQ_lt_n w hc,
      renQ_ne hw ha hc (by omega)]
  · simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w hi]
  · have ha : a < m := by omega
    have hc : c < m := by omega
    simp [renG, renK, GInstr.wellFormed, KInstr.wellFormed, renQ_lt_n w ha, renQ_lt_n w hc,
      renQ_ne hw ha hc (by omega)]

/-! ## Lists -/

/-- **R2.** -/
theorem wf_ren {w : Fin m → Fin n} (hw : Function.Injective w) :
    ∀ l : List GInstr, wfG m l = true → wfG n (l.map (renG w)) = true
  | [], _ => rfl
  | i :: l, h => by
    obtain ⟨hi, hl⟩ := wf_cons h
    simp only [List.map_cons, wfG, List.all_cons, Bool.and_eq_true]
    exact ⟨wf_ren1 hw i hi, wf_ren hw l hl⟩

theorem hmrVars_ren (w : Fin m → Fin n) (l : List GInstr) :
    hmrVars (l.map (renG w)) = hmrVars l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, hmrVars_cons, hmrVars_cons, ih]
    rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> rfl

theorem sstep_ren (w : Fin m → Fin n) (W : ℕ) (i : GInstr) :
    G5P2Proof.sstep W (renG w i) = G5P2Proof.sstep W i := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> rfl

/-- the read-before-write scan reads store variables only -/
theorem scan_ren (w : Fin m → Fin n) :
    ∀ (l : List GInstr) (W : ℕ), G5P2Proof.scan W (l.map (renG w)) = G5P2Proof.scan W l
  | [], _ => rfl
  | i :: l, W => by
    simp only [List.map_cons, G5P2Proof.scan, sstep_ren, scan_ren w l]

/-- **R3 (classical map).** -/
theorem pull_brun {w : Fin m → Fin n} (hw : Function.Injective w) :
    ∀ (l : List GInstr) (β : BitAssignment n), wfG m l = true →
      pull w (brun (l.map (renG w)) β) = brun l (pull w β)
  | [], _, _ => rfl
  | i :: l, β, h => by
    obtain ⟨hi, hl⟩ := wf_cons h
    simp only [List.map_cons, brun]
    rw [pull_brun hw l _ hl, pull_bstep hw β i hi]

/-- **R3 (bystander wires).**  The renamed list does not change the bit of a wire outside the
range of `w`. -/
theorem brun_out (w : Fin m → Fin n) :
    ∀ (l : List GInstr) (β : BitAssignment n), wfG m l = true → ∀ x : Fin n, (∀ q, w q ≠ x) →
      brun (l.map (renG w)) β x = β x
  | [], _, _, _, _ => rfl
  | i :: l, β, h, x, hx => by
    obtain ⟨hi, hl⟩ := wf_cons h
    simp only [List.map_cons, brun]
    rw [brun_out w l _ hl x hx, bstep_out w β i hi x hx]

theorem pre_ren {w : Fin m → Fin n} (hw : Function.Injective w) :
    ∀ (l : List GInstr) (v : ℕ) (β : BitAssignment n), wfG m l = true →
      pre (l.map (renG w)) v β = pre l v (pull w β)
  | [], _, _, _ => rfl
  | i :: l, v, β, h => by
    obtain ⟨hi, hl⟩ := wf_cons h
    simp only [List.map_cons, pre]
    rw [writes_ren, phv_ren w β i hi, pre_ren hw l v _ hl, pull_bstep hw β i hi]

theorem hcond_ren {w : Fin m → Fin n} (hw : Function.Injective w) (l : List GInstr)
    (hl : wfG m l = true) (β : BitAssignment n) (i : GInstr) (hi : i.wellFormed m = true)
    (h : hcond outZero l (pull w β) i) : hcond outZero (l.map (renG w)) β (renG w i) := by
  rcases i with (q | ⟨a, b, t⟩ | ⟨c, t⟩ | q | q | ⟨a, c⟩ | ⟨q, v'⟩ | ⟨a, c, v'⟩) | ⟨q, v'⟩ | ⟨a, c, v'⟩ <;>
    simp [GInstr.wellFormed, KInstr.wellFormed] at hi <;>
    simp only [renG, renK, hcond, outZero, ite_self, add_zero] at h ⊢
  rw [getW_ren w β hi, pre_ren hw l v' _ hl, pull_setW hw β hi]
  exact h

/-- **R3 (validity, zero reading).** -/
theorem VF_ren {w : Fin m → Fin n} (hw : Function.Injective w) :
    ∀ (l : List GInstr) (β : BitAssignment n), wfG m l = true →
      VF outZero l (pull w β) → VF outZero (l.map (renG w)) β
  | [], _, _, _ => trivial
  | i :: l, β, h, hv => by
    obtain ⟨hi, hl⟩ := wf_cons h
    obtain ⟨h1, h2, h3⟩ := hv
    refine ⟨(lok_ren w β i hi).mpr h1, hcond_ren hw l hl β i hi h2, ?_⟩
    rw [← pull_bstep hw β i hi] at h3
    exact VF_ren hw l _ hl h3

/-! ## The chain theorem with functional validity -/

/-- The `G5P1Proof.chain_meas_core` (first conjunct) with the validity hypothesis in the
functional form `VF` (the proof is the proof text; ingredients: `core`, `brun_inj`,
`realizesWithDebt_restrict`, `ext_eq_pre`). -/
theorem chain_VF {n : ℕ} (l : List GInstr) (out : ℕ → BitAssignment n → ZMod 2)
    (S : BitAssignment n → Prop) (hwf : wfG n l = true) (hS : ∀ β, S β → VF out l β) :
    RealizesWithDebt (translateG (n := n) l) S (brun l) (wrG l) (extDebt l) (outDebt l out) := by
  let U := Finset.range (varBound l)
  have hU : UOK U l := by
    rintro v (h | h)
    · exact Finset.mem_range.mpr (lt_varBound_hmr h)
    · exact Finset.mem_range.mpr (lt_varBound_cond h)
  have h0 := core out U l.length l le_rfl hwf hU ∅
  have hinj := brun_inj out l hwf
  have h1 := realizesWithDebt_restrict h0 (S' := S) hS hinj
  refine realizesWithDebt_congr_out (realizesWithDebt_congr_in h1 ?_) ?_
  · intro σ β _
    simp only [ind, Aval, Finset.notMem_empty, false_and, if_false, add_zero, extDebt]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [ext_eq_pre l β (Finset.mem_range.mp hv)]
    split_ifs <;> simp
  · intro σ γ _
    simp only [outd, outDebt, Finset.notMem_empty, false_or]
    rw [← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup]
    have hsub : (hmrVars l).toFinset ⊆ U := fun v hv ↦
      Finset.mem_range.mpr (lt_varBound_hmr (List.mem_toFinset.mp hv))
    rw [← Finset.sum_subset hsub (f := fun v ↦
      (if σ v = 1 then 1 else 0) * (if v ∈ hmrVars l then out v γ else 0)) ?_]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [if_pos (List.mem_toFinset.mp hv)]
      split_ifs <;> simp
    · intro v _ hv
      rw [if_neg (fun h ↦ hv (List.mem_toFinset.mpr h))]
      simp

end A4Proof
