/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Two facts about `b_add_C0` taken from the L-P1 proof (`LP1Proof/B1Final.lean`: `q102_zero`,
`q107_zero`), restated for the classical map `brun` of the extended instruction list
`G5P1Spec.Data.bAddC0`.

`c0_clean`: if the six scratch wires 51, 52, 53, 101, 106, 107 are 0 before `b_add_C0`, then wires
102 and 107 are 0 after it. (These two wires hold comparator bits that are erased semantically, not
by a mirrored uncomputation; this is the only place where the hybrid simulator of `Hyb.lean` needs
an arithmetic fact.)

Method: a bits-only checked symbolic run `cbrun` of the instruction list with the atom table
`LP1Proof.B1.T`, from the initial state `st0` to the final state `stF`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Sym
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Final
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Main
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.BAddC0

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof
open LP1Proof.B1 (AD tog fx fev av av_spec gs ss gs_ss Rel fev_nil fev_cons fev_tog fev_fx)

/-- one instruction of the bits-only symbolic run -/
def cb1 (T : List AD) (s : List (List ℕ) × ℕ) : GInstr → Option (List (List ℕ) × ℕ)
  | .base (.r _) => some s
  | .base (.ccx a b t) =>
      if a < 108 ∧ b < 108 ∧ t < 108 ∧ T[s.2]? = some (.mul (gs s.1 a) (gs s.1 b)) ∧
          (∀ j ∈ gs s.1 a ++ gs s.1 b, j < s.2) then
        some (ss s.1 t (tog s.2 (gs s.1 t)), s.2 + 1)
      else none
  | .base (.cx c t) =>
      if c < 108 ∧ t < 108 then some (ss s.1 t (fx (gs s.1 c) (gs s.1 t)), s.2) else none
  | .base (.x q) =>
      if q < 108 ∧ T[108]? = some .one then some (ss s.1 q (tog 108 (gs s.1 q)), s.2) else none
  | .base (.hmr q _) => if q < 108 then some (ss s.1 q [], s.2) else none
  | .base (.czIf _ _ _) => some s
  | _ => none

/-- bits-only symbolic run -/
def cbrun (T : List AD) : List GInstr → List (List ℕ) × ℕ → Option (List (List ℕ) × ℕ)
  | [], s => some s
  | i :: l, s =>
      match cb1 T s i with
      | some s' => cbrun T l s'
      | none => none

theorem cb1_sound (T : List AD) (β₀ : BitAssignment 108) (s s' : List (List ℕ) × ℕ)
    (β : BitAssignment 108) (i : GInstr) (h : cb1 T s i = some s') (hr : Rel T β₀ s.1 β) :
    Rel T β₀ s'.1 (bstep β i) := by
  cases i with
  | base k =>
    cases k with
    | r q =>
      simp only [cb1, Option.some.injEq] at h
      subst h
      exact hr
    | ccx a b t =>
      simp only [cb1] at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ha, hb, ht, hT, hidx⟩ := hc
      have hk : av T β₀ s.2 = fev T β₀ (gs s.1 a) * fev T β₀ (gs s.1 b) := by
        rw [av_spec T β₀ s.2 _ hT (by simpa [AD.idx] using hidx)]; rfl
      refine rel_set hr ht _ _ ?_
      rw [fev_tog, hk, rel_get hr ha, rel_get hr hb, rel_get hr ht]; ring
    | cx c t =>
      simp only [cb1] at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      refine rel_set hr hc.2 _ _ ?_
      rw [fev_fx, rel_get hr hc.1, rel_get hr hc.2]; ring
    | x q =>
      simp only [cb1] at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      refine rel_set hr hc.1 _ _ ?_
      rw [fev_tog, av_spec T β₀ 108 .one hc.2 (by simp [AD.idx]), rel_get hr hc.1]
      simp only [LP1Proof.B1.dv]; ring
    | z q => simp [cb1] at h
    | cz a c => simp [cb1] at h
    | hmr q v =>
      simp only [cb1] at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      exact rel_set hr hc _ _ (fev_nil T β₀).symm
    | czIf a c v =>
      simp only [cb1, Option.some.injEq] at h
      subst h
      exact hr
  | condZ q v => simp [cb1] at h
  | condCZ a c v => simp [cb1] at h

theorem cbrun_sound (T : List AD) (β₀ : BitAssignment 108) :
    ∀ (l : List GInstr) (s s' : List (List ℕ) × ℕ) (β : BitAssignment 108),
      cbrun T l s = some s' → Rel T β₀ s.1 β → Rel T β₀ s'.1 (brun l β)
  | [], s, s', β, h, hr => by
      simp only [cbrun, Option.some.injEq] at h
      subst h
      exact hr
  | i :: l, s, s', β, h, hr => by
      simp only [cbrun] at h
      split at h
      · rename_i s1 e
        exact cbrun_sound T β₀ l s1 s' _ h (cb1_sound T β₀ s s1 β i e hr)
      · cases h

set_option maxRecDepth 100000 in
/-- the bits-only run of `b_add_C0` reaches the final symbolic state -/
theorem c0_ck : cbrun LP1Proof.B1.T G5P1Spec.Data.bAddC0 (LP1Proof.B1.st0, 109) =
    some (LP1Proof.B1.stF, 154) := by decide +kernel

/-- **wires 102 and 107 are 0 after `b_add_C0`** when its six scratch wires are 0 before it. -/
theorem c0_clean (β : BitAssignment 108)
    (hs : ∀ w : Fin 108, (w.val = 51 ∨ w.val = 52 ∨ w.val = 53 ∨ w.val = 101 ∨ w.val = 106 ∨
      w.val = 107) → β w = 0) :
    getW (brun G5P1Spec.Data.bAddC0 β) 102 = 0 ∧ getW (brun G5P1Spec.Data.bAddC0 β) 107 = 0 := by
  have h0 : Rel LP1Proof.B1.T β LP1Proof.B1.st0 β := by
    refine ⟨LP1Proof.B1.st0_length, fun w ↦ ?_⟩
    rw [LP1Proof.B1.gs_st0]
    split_ifs with h
    · rw [hs w h]; rfl
    · rw [LP1Proof.B1.fev_single]
  have hF := cbrun_sound LP1Proof.B1.T β _ _ _ β c0_ck h0
  exact ⟨by rw [rel_get hF (by omega : 102 < 108)]; exact LP1Proof.B1.q102_zero β,
    by rw [rel_get hF (by omega : 107 < 108)]; exact LP1Proof.B1.q107_zero β⟩

end A2BTProof
