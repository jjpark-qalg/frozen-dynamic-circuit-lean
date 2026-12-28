/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

A **checked symbolic simulator on the extended instruction lists** (`GInstr`), for segments in which
every measurement is erased at once (`HMR q v ; CZ a c if v`, the L-P1 `andUncompute` pair).

A wire value is an affine form over GF(2) (a sorted list of atom indices); the atoms are given by a
table `T` (`LP1Proof.B1.AD`: an input bit, the constant 1, or a product of two forms over earlier
atoms). The atom machinery (`AD`, `tog`, `fx`, `fev`, `av`, `gs`, `ss`, `Rel`) is the one of
`LP1Proof/B1Sim.lean`, reused unchanged. New here: the run is over `GInstr` lists and the conclusion
is stated for the functional semantics `brun` / `VF` of `G5P1Proof/Func.lean` (so, by
`A2BTProof.validG_iff_VF` and `runG_eq`, for `validG` / `runG`).

* `ckL T l (σ, k)` — runs `l` symbolically from the state `σ` with `k` atoms used; it fails (`none`)
  unless every `R q` is on a wire whose form is `[]`, every `CCX a b t` defines the next atom of
  `T`, and every `HMR q v` is followed by `CZ a c if v` with the form of `q` being the atom `mul
  (form a) (form c)`. Any other instruction (`Z`, `CZ`, a lone `HMR`, a conditional phase that does
  not follow its `HMR`) makes it fail.
* `ckL_sound` — a successful run gives `VF out l β` for every outgoing reading `out` that is 0 on
  the variables written in `l`, the relation of the final symbolic state with `brun l β`, and `pre l
  w γ = 0` for every variable and state (the list pays no earlier debt).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.RunTools
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Sim

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof
open LP1Proof.B1 (AD tog fx fev av av_spec gs ss gs_ss Rel fev_nil fev_cons fev_tog fev_fx z2_add_self)

/-- Checked symbolic run of an instruction list (see the header). -/
def ckL (T : List AD) : List GInstr → List (List ℕ) × ℕ → Option (List (List ℕ) × ℕ)
  | [], s => some s
  | .base (.r q) :: rest, s =>
      if q < 108 ∧ gs s.1 q = [] then ckL T rest s else none
  | .base (.ccx a b t) :: rest, s =>
      if a < 108 ∧ b < 108 ∧ t < 108 ∧ a ≠ t ∧ b ≠ t ∧
          T[s.2]? = some (.mul (gs s.1 a) (gs s.1 b)) ∧ (∀ j ∈ gs s.1 a ++ gs s.1 b, j < s.2) then
        ckL T rest (ss s.1 t (tog s.2 (gs s.1 t)), s.2 + 1)
      else none
  | .base (.cx c t) :: rest, s =>
      if c < 108 ∧ t < 108 ∧ c ≠ t then ckL T rest (ss s.1 t (fx (gs s.1 c) (gs s.1 t)), s.2)
      else none
  | .base (.x q) :: rest, s =>
      if q < 108 ∧ T[108]? = some .one then ckL T rest (ss s.1 q (tog 108 (gs s.1 q)), s.2)
      else none
  | .base (.hmr q v) :: .base (.czIf a c v') :: rest, s =>
      match gs s.1 q with
      | [j] =>
          if v = v' ∧ q < 108 ∧ a < 108 ∧ c < 108 ∧ q ≠ a ∧ q ≠ c ∧
              T[j]? = some (.mul (gs s.1 a) (gs s.1 c)) ∧ (∀ i ∈ gs s.1 a ++ gs s.1 c, i < j) then
            ckL T rest (ss s.1 q [], s.2)
          else none
      | _ => none
  | _, _ => none

theorem rel_get {T : List AD} {β₀ : BitAssignment 108} {σ : List (List ℕ)} {β : BitAssignment 108}
    (hr : Rel T β₀ σ β) {q : ℕ} (hq : q < 108) : getW β q = fev T β₀ (gs σ q) := by
  rw [getW, dif_pos hq]
  exact hr.2 ⟨q, hq⟩

theorem rel_set {T : List AD} {β₀ : BitAssignment 108} {σ : List (List ℕ)} {β : BitAssignment 108}
    (hr : Rel T β₀ σ β) {t : ℕ} (ht : t < 108) (f : List ℕ) (x : ZMod 2) (hx : x = fev T β₀ f) :
    Rel T β₀ (ss σ t f) (setW β t x) := by
  refine ⟨by simp [ss, hr.1], fun w ↦ ?_⟩
  rw [gs_ss _ _ _ _ (by rw [hr.1]; exact ht)]
  simp only [setW]
  by_cases hw : w.val = t
  · rw [if_pos hw, if_pos hw, hx]
  · rw [if_neg hw, if_neg hw]
    exact hr.2 w

theorem getW_setW_ne (β : BitAssignment 108) {q a : ℕ} (x : ZMod 2) (h : q ≠ a) :
    getW (setW β q x) a = getW β a := by
  simp only [getW, setW]
  split
  · rw [if_neg (fun e ↦ h e.symm)]
  · rfl

theorem ckL_sound (T : List AD) (β₀ : BitAssignment 108) :
    ∀ (l : List GInstr) (s s' : List (List ℕ) × ℕ) (β : BitAssignment 108)
      (out : ℕ → BitAssignment 108 → ZMod 2),
      ckL T l s = some s' → Rel T β₀ s.1 β → (∀ v ∈ hmrVars l, ∀ γ, out v γ = 0) →
      VF out l β ∧ Rel T β₀ s'.1 (brun l β) ∧ (∀ w (γ : BitAssignment 108), pre l w γ = 0) := by
  intro l s
  induction l, s using ckL.induct T with
  | case1 s =>
    intro s' β out h hr _
    simp only [ckL, Option.some.injEq] at h
    subst h
    exact ⟨trivial, hr, fun _ _ ↦ rfl⟩
  | case2 q rest s hc ih =>
    intro s' β out h hr ho
    simp only [ckL, if_pos hc] at h
    obtain ⟨h1, h2, h3⟩ := ih s' β out h hr (fun v hv γ ↦ ho v (mem_hmrVars_cons_of_mem hv) γ)
    refine ⟨⟨?_, trivial, h1⟩, h2, fun w γ ↦ ?_⟩
    · change getW β q = 0
      rw [rel_get hr hc.1, hc.2, fev_nil]
    · simp only [pre, writes, phv, bstep, Bool.false_eq_true, if_false, zero_add]
      exact h3 w γ
  | case3 q rest s hc =>
    intro s' β out h
    simp [ckL, if_neg hc] at h
  | case4 a b t rest s hc ih =>
    intro s' β out h hr ho
    simp only [ckL, if_pos hc] at h
    obtain ⟨ha, hb, ht, hat, hbt, hT, hidx⟩ := hc
    have hk : av T β₀ s.2 = fev T β₀ (gs s.1 a) * fev T β₀ (gs s.1 b) := by
      rw [av_spec T β₀ s.2 _ hT (by simpa [AD.idx] using hidx)]; rfl
    have hr' : Rel T β₀ (ss s.1 t (tog s.2 (gs s.1 t)))
        (bstep β (.base (.ccx a b t))) := by
      refine rel_set hr ht _ _ ?_
      rw [fev_tog, hk, rel_get hr ha, rel_get hr hb, rel_get hr ht]; ring
    obtain ⟨h1, h2, h3⟩ := ih s' _ out h hr' (fun v hv γ ↦ ho v (mem_hmrVars_cons_of_mem hv) γ)
    refine ⟨⟨trivial, trivial, h1⟩, h2, fun w γ ↦ ?_⟩
    simp only [pre, writes, phv, Bool.false_eq_true, if_false, zero_add]
    exact h3 w _
  | case5 a b t rest s hc =>
    intro s' β out h
    simp [ckL, if_neg hc] at h
  | case6 c t rest s hc ih =>
    intro s' β out h hr ho
    simp only [ckL, if_pos hc] at h
    obtain ⟨hc1, ht, hct⟩ := hc
    have hr' : Rel T β₀ (ss s.1 t (fx (gs s.1 c) (gs s.1 t))) (bstep β (.base (.cx c t))) := by
      refine rel_set hr ht _ _ ?_
      rw [fev_fx, rel_get hr hc1, rel_get hr ht]; ring
    obtain ⟨h1, h2, h3⟩ := ih s' _ out h hr' (fun v hv γ ↦ ho v (mem_hmrVars_cons_of_mem hv) γ)
    refine ⟨⟨trivial, trivial, h1⟩, h2, fun w γ ↦ ?_⟩
    simp only [pre, writes, phv, Bool.false_eq_true, if_false, zero_add]
    exact h3 w _
  | case7 c t rest s hc =>
    intro s' β out h
    simp [ckL, if_neg hc] at h
  | case8 q rest s hc ih =>
    intro s' β out h hr ho
    simp only [ckL, if_pos hc] at h
    have hr' : Rel T β₀ (ss s.1 q (tog 108 (gs s.1 q))) (bstep β (.base (.x q))) := by
      refine rel_set hr hc.1 _ _ ?_
      rw [fev_tog, av_spec T β₀ 108 .one hc.2 (by simp [AD.idx]), rel_get hr hc.1]
      simp only [LP1Proof.B1.dv]; ring
    obtain ⟨h1, h2, h3⟩ := ih s' _ out h hr' (fun v hv γ ↦ ho v (mem_hmrVars_cons_of_mem hv) γ)
    refine ⟨⟨trivial, trivial, h1⟩, h2, fun w γ ↦ ?_⟩
    simp only [pre, writes, phv, Bool.false_eq_true, if_false, zero_add]
    exact h3 w _
  | case9 q rest s hc =>
    intro s' β out h
    simp [ckL, if_neg hc] at h
  | case10 q v a c v' rest s j hj hc ih =>
    intro s' β out h hr ho
    simp only [ckL, hj, if_pos hc] at h
    obtain ⟨rfl, hq, ha, hcc, hqa, hqc, hT, hidx⟩ := hc
    have hval : getW β q = getW β a * getW β c := by
      rw [rel_get hr hq, rel_get hr ha, rel_get hr hcc, hj, fev_cons, fev_nil, add_zero,
        av_spec T β₀ j _ hT (by simpa [AD.idx] using hidx)]
      rfl
    have hr' : Rel T β₀ (ss s.1 q []) (setW β q 0) := rel_set hr hq _ _ (fev_nil T β₀).symm
    have hmem : ∀ u ∈ hmrVars rest, ∀ γ, out u γ = 0 := fun u hu γ ↦
      ho u (mem_hmrVars_cons_of_mem (mem_hmrVars_cons_of_mem hu)) γ
    obtain ⟨h1, h2, h3⟩ := ih s' _ out h hr' hmem
    have hv0 : ∀ γ, out v γ = 0 := fun γ ↦ ho v (by simp [hmrVars]) γ
    refine ⟨⟨trivial, ?_, trivial, trivial, h1⟩, h2, fun w γ ↦ ?_⟩
    · change getW β q = pre (.base (.czIf a c v) :: rest) v (setW β q 0) +
        (if v ∈ hmrVars (.base (.czIf a c v) :: rest) then 0 else out v _)
      have e1 : pre (.base (.czIf a c v) :: rest) v (setW β q 0) =
          getW (setW β q 0) a * getW (setW β q 0) c := by
        simp only [pre, writes, phv, bstep, Bool.false_eq_true, if_false, if_true]
        rw [h3 v _, add_zero]
      rw [e1, getW_setW_ne _ _ hqa, getW_setW_ne _ _ hqc, hval, hv0]
      simp
    · simp only [pre, writes, phv, bstep, Bool.false_eq_true, if_false]
      by_cases hvw : v = w
      · simp [hvw]
      · simp only [beq_iff_eq, hvw, if_false, zero_add]
        exact h3 w _
  | case11 q v a c v' rest s j hj hc =>
    intro s' β out h
    simp [ckL, hj, if_neg hc] at h
  | case12 q v a c v' rest s hx =>
    intro s' β out h
    simp only [ckL] at h
    cases h
  | case13 l s h1 h2 h3 h4 h5 h6 =>
    intro s' β out h
    unfold ckL at h
    split at h
    · exact (h1 rfl).elim
    · exact (h2 _ _ rfl).elim
    · exact (h3 _ _ _ _ rfl).elim
    · exact (h4 _ _ _ rfl).elim
    · exact (h5 _ _ rfl).elim
    · exact (h6 _ _ _ _ _ _ rfl).elim
    · simp at h

end A2BTProof
