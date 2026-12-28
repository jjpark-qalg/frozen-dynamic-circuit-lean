/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Tools for `full_run`: the functional reading of the simulator, and cutting the list into segments.

`G5P1Proof/Func.lean` gives the functional reading of the simulator in ONE direction (`validG_VF
: validG l out β = true → VF out l β`). `full_run` needs the other direction, and a way to cut the
38,376-instruction list into segments:

* `validG_of_VF`, `validG_iff_VF` — `validG l out β = true ↔ VF out l β`;
* `brun_append`, `runG_append` — the classical map of `a ++ b` is the composition;
* `VF_append`, `validG_append` — validity of `a ++ b` for the outgoing reading `out` is validity of
  `a` for the reading `outMid out b` (what `b` still pays for a record of `a`, plus `out` after `b`
  if `b` does not write the variable again) together with validity of `b` after `a`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Func

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof

variable {n : ℕ}

/-! ## Appending lists -/

theorem brun_append (a b : List GInstr) (β : BitAssignment n) :
    brun (a ++ b) β = brun b (brun a β) := by
  induction a generalizing β with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, brun]
    exact ih _

theorem runG_append (a b : List GInstr) (β : BitAssignment n) :
    runG (a ++ b) β = runG b (runG a β) := by
  rw [runG_eq, runG_eq, runG_eq, brun_append]

theorem hmrVars_append (a b : List GInstr) : hmrVars (a ++ b) = hmrVars a ++ hmrVars b := by
  simp [hmrVars, List.filterMap_append]

theorem mem_hmrVars_of_writes {i : GInstr} {v : ℕ} (l : List GInstr) (h : writes i v = true) :
    v ∈ hmrVars (i :: l) := by
  cases i with
  | base k =>
    cases k with
    | hmr q w =>
      simp only [writes, beq_iff_eq] at h
      subst h
      simp [hmrVars_cons]
    | _ => simp [writes] at h
  | _ => simp [writes] at h

theorem mem_hmrVars_cons_iff {i : GInstr} {l : List GInstr} {v : ℕ} (hw : writes i v = false) :
    v ∈ hmrVars (i :: l) ↔ v ∈ hmrVars l :=
  ⟨fun h ↦ mem_hmrVars_of_cons h hw, mem_hmrVars_cons_of_mem⟩

theorem exists_hmr_of_writes {i : GInstr} {v : ℕ} (h : writes i v = true) :
    ∃ q, i = .base (.hmr q v) := by
  cases i with
  | base k =>
    cases k with
    | hmr q w =>
      simp only [writes, beq_iff_eq] at h
      exact ⟨q, by rw [h]⟩
    | _ => simp [writes] at h
  | _ => simp [writes] at h

theorem pre_append (a b : List GInstr) (v : ℕ) (β : BitAssignment n) :
    pre (a ++ b) v β = pre a v β + (if v ∈ hmrVars a then 0 else pre b v (brun a β)) := by
  induction a generalizing β with
  | nil => simp [pre, brun, hmrVars]
  | cons i a ih =>
    simp only [List.cons_append, pre, brun]
    by_cases hw : writes i v = true
    · rw [if_pos hw, if_pos hw, if_pos (mem_hmrVars_of_writes a hw), add_zero]
    · have hw' : writes i v = false := by simpa using hw
      rw [if_neg hw, if_neg hw, ih]
      simp only [mem_hmrVars_cons_iff hw', add_assoc]

/-- the outgoing reading seen by a prefix `a` when the suffix `b` follows: what `b` pays on `v`
before writing `v` again, plus `out v` after `b` if `b` never writes `v` -/
def outMid (out : ℕ → BitAssignment n → ZMod 2) (b : List GInstr) :
    ℕ → BitAssignment n → ZMod 2 :=
  fun v γ ↦ pre b v γ + (if v ∈ hmrVars b then 0 else out v (brun b γ))

theorem hcond_append (out : ℕ → BitAssignment n → ZMod 2) (a b : List GInstr)
    (β : BitAssignment n) (i : GInstr) :
    hcond out (a ++ b) β i ↔ hcond (outMid out b) a β i := by
  cases i with
  | base k =>
    cases k with
    | hmr q v =>
      simp only [hcond, outMid, pre_append, brun_append, hmrVars_append, List.mem_append]
      by_cases ha : v ∈ hmrVars a <;> by_cases hb : v ∈ hmrVars b <;> simp [ha, hb, add_assoc]
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- **validity of an appended list, functional form** -/
theorem VF_append (out : ℕ → BitAssignment n → ZMod 2) (a b : List GInstr) (β : BitAssignment n) :
    VF out (a ++ b) β ↔ VF (outMid out b) a β ∧ VF out b (brun a β) := by
  induction a generalizing β with
  | nil => simp [VF, brun]
  | cons i a ih =>
    simp only [List.cons_append, VF, brun, ih, hcond_append]
    tauto

/-! ## The converse of `validG_VF` -/

theorem step_ok_of {s : SimSt} (hs : s.st.size = n) (i : GInstr) (hok : s.ok = true)
    (hl : lok (s.bits (n := n)) i)
    (hw : ∀ q w, i = .base (.hmr q w) → s.wrt.getD w false = true → s.res.getD w 0 = 0) :
    (s.step i).ok = true := by
  cases i with
  | base k =>
    cases k with
    | r q =>
      simp only [SimSt.step, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hok, ?_⟩
      simp only [lok] at hl
      rw [bit_eq hs]
      exact hl
    | z q => exact False.elim hl
    | cz a c => exact False.elim hl
    | hmr q w =>
      simp only [SimSt.step, Bool.and_eq_true]
      refine ⟨hok, ?_⟩
      by_cases h : s.wrt.getD w false = true
      · simp [h, hw q w rfl h]
      · simp [h]
    | ccx a b t => exact hok
    | cx c t => exact hok
    | x q => exact hok
    | czIf a c w =>
      simp only [SimSt.step, pay_ok]
      exact hok
  | condZ q w =>
    simp only [SimSt.step, pay_ok]
    exact hok
  | condCZ a c w =>
    simp only [SimSt.step, pay_ok]
    exact hok

theorem zmod2_cancel (x y z : ZMod 2) : x + y + z + x = y + z := by
  have h : x + x = 0 := CharTwo.add_self_eq_zero x
  calc x + y + z + x = (x + x) + (y + z) := by ring
    _ = y + z := by rw [h, zero_add]

theorem fold_valid {M : ℕ} (out : ℕ → BitAssignment n → ZMod 2) {s : SimSt} (hs : Sized n M s)
    (l : List GInstr) (hM : ∀ v ∈ hmrVars l, v < M) (hok : s.ok = true)
    (hvf : VF out l (s.bits (n := n)))
    (hp : ∀ v, v < M → s.wrt.getD v false = true →
      s.res.getD v 0 = pre l v (s.bits (n := n)) +
        (if v ∈ hmrVars l then 0 else out v (brun l (s.bits (n := n))))) :
    (l.foldl SimSt.step s).ok = true ∧
      ∀ v, v < M → (s.wrt.getD v false = true ∨ v ∈ hmrVars l) →
        (l.foldl SimSt.step s).res.getD v 0 = out v ((l.foldl SimSt.step s).bits (n := n)) := by
  induction l generalizing s with
  | nil =>
    refine ⟨hok, fun v hv h ↦ ?_⟩
    rcases h with h | h
    · have h1 := hp v hv h
      simpa [pre, brun, hmrVars] using h1
    · simp [hmrVars] at h
  | cons i l ih =>
    obtain ⟨hlok, hcnd, hvf'⟩ := hvf
    have hs1 := step_sized hs i
    have hM' : ∀ v ∈ hmrVars l, v < M := fun v hv ↦ hM v (mem_hmrVars_cons_of_mem hv)
    have hb : (s.step i).bits (n := n) = bstep (s.bits (n := n)) i := step_bits hs.1 i
    have hok1 : (s.step i).ok = true := by
      refine step_ok_of hs.1 i hok hlok ?_
      intro q w hi hw
      subst hi
      have hwM : w < M := hM w (by simp [hmrVars_cons])
      have h1 := hp w hwM hw
      simpa [pre, writes, hmrVars_cons] using h1
    have hp1 : ∀ v, v < M → (s.step i).wrt.getD v false = true →
        (s.step i).res.getD v 0 = pre l v ((s.step i).bits (n := n)) +
          (if v ∈ hmrVars l then 0 else out v (brun l ((s.step i).bits (n := n)))) := by
      intro v hv hw1
      rw [hb]
      rw [step_wrt hs i hv] at hw1
      by_cases hwi : writes i v = true
      · obtain ⟨q, rfl⟩ := exists_hmr_of_writes hwi
        rw [step_res_hmr hs q hv]
        exact hcnd
      · have hwi' : writes i v = false := by simpa using hwi
        have hws : s.wrt.getD v false = true := by simpa [hwi'] using hw1
        rw [step_res hs i hv hwi', hws, if_pos rfl, hp v hv hws]
        simp only [pre, brun, mem_hmrVars_cons_iff hwi', if_neg hwi]
        exact zmod2_cancel _ _ _
    have hvf1 : VF out l ((s.step i).bits (n := n)) := by rw [hb]; exact hvf'
    obtain ⟨hokf, hresf⟩ := ih hs1 hM' hok1 hvf1 hp1
    simp only [List.foldl_cons]
    refine ⟨hokf, fun v hv h ↦ hresf v hv ?_⟩
    rw [step_wrt hs i hv]
    rcases h with h | h
    · left; simp [h]
    · by_cases hwi : writes i v = true
      · left; simp [hwi]
      · right; exact mem_hmrVars_of_cons h (by simpa using hwi)

/-- **the converse of the `G5P1Proof.validG_VF`** -/
theorem validG_of_VF (l : List GInstr) (out : ℕ → BitAssignment n → ZMod 2) (β : BitAssignment n)
    (h : VF out l β) : validG l out β = true := by
  have hs := init_sized (n := n) (varBound l) β
  have hvf : VF out l ((SimSt.init (varBound l) β).bits (n := n)) := by rw [init_bits]; exact h
  obtain ⟨hok, hres⟩ := fold_valid out hs l (fun v hv ↦ lt_varBound_hmr hv) rfl hvf
    (fun v hv hw ↦ by rw [init_wrt] at hw; cases hw)
  simp only [validG, simG, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hok, fun v hv ↦ decide_eq_true (hres v (lt_varBound_hmr hv) (Or.inr hv))⟩

theorem validG_iff_VF (l : List GInstr) (out : ℕ → BitAssignment n → ZMod 2)
    (β : BitAssignment n) : validG l out β = true ↔ VF out l β :=
  ⟨validG_VF l out β, validG_of_VF l out β⟩

/-- **validity of an appended list, simulator form** -/
theorem validG_append (out : ℕ → BitAssignment n → ZMod 2) (a b : List GInstr)
    (β : BitAssignment n) :
    validG (a ++ b) out β = true ↔
      validG a (outMid out b) β = true ∧ validG b out (runG a β) = true := by
  rw [validG_iff_VF, validG_iff_VF, validG_iff_VF, VF_append, runG_eq]

end A2BTProof

#print axioms A2BTProof.validG_iff_VF
#print axioms A2BTProof.validG_append
#print axioms A2BTProof.runG_append
#print axioms A2BTProof.VF_append
