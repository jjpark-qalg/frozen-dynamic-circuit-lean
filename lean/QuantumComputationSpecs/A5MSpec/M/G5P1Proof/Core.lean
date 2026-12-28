/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The general chain theorem with measurement-time debts, `G5P1Proof.chain_meas_core` (same
statement as `G5P1Spec.Chain.chain_meas`).

Method (suffix induction). For a suffix `l` run from the current state `γ`, and the set `O` of
variables written before it, the remaining debt of variable `v` is `Aval O l v γ = pre l v γ + [v ∈
O ∧ v not written in l] · out v (brun l γ)`. The translated suffix realizes its run with incoming
debt `ind O l` (= `Σ_v [σ v = 1] · Aval`) and outgoing debt `outd O l` (= `Σ_{v ∈ O ∪ written} [σ v
= 1] · out v`). A head `HMR q v` measures a wire whose value is, on valid inputs, exactly `Aval
(insert v O) l v` of the next state (`hcond`), so the deferred-measurement piece `hmr_debt` produces
precisely the debt the suffix expects. No invariance of any function is needed. For `O = ∅` the
debts are `extDebt l` and `outDebt l out` (`Func.lean`: the array simulator computes `pre`, `brun`,
`VF`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Func
public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.QPieces

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5P1Proof

open LP1Spec LP1Proof G5P1Spec

variable {n : ℕ}

/-! ## Debts of a suffix -/

section Debts

variable (out : ℕ → BitAssignment n → ZMod 2) (U : Finset ℕ)

/-- remaining debt of `v` for the suffix `l` run from `γ`, with `O` written before -/
def Aval (O : Finset ℕ) (l : List GInstr) (v : ℕ) (γ : BitAssignment n) : ZMod 2 :=
  pre l v γ + (if v ∈ O ∧ v ∉ hmrVars l then out v (brun l γ) else 0)

/-- incoming debt of the suffix -/
def ind (O : Finset ℕ) (l : List GInstr) : Debt ℕ n :=
  fun σ γ ↦ ∑ v ∈ U, (if σ v = 1 then 1 else 0) * Aval out O l v γ

/-- outgoing debt of the suffix -/
def outd (O : Finset ℕ) (l : List GInstr) : Debt ℕ n :=
  fun σ δ ↦ ∑ v ∈ U, (if σ v = 1 then 1 else 0) *
    (if v ∈ O ∨ v ∈ hmrVars l then out v δ else 0)

end Debts

/-- not an `HMR` -/
def NotHmr (i : GInstr) : Prop := ∀ q v, i ≠ .base (.hmr q v)

theorem hmrVars_cons_notHmr {i : GInstr} (h : NotHmr i) (l : List GInstr) :
    hmrVars (i :: l) = hmrVars l := by
  rw [hmrVars_cons]
  cases i with
  | base k =>
    cases k with
    | hmr q v => exact absurd rfl (h q v)
    | _ => rfl
  | _ => rfl

theorem writes_notHmr {i : GInstr} (h : NotHmr i) (v : ℕ) : writes i v = false := by
  cases i with
  | base k =>
    cases k with
    | hmr q w => exact absurd rfl (h q w)
    | _ => rfl
  | _ => rfl

theorem Aval_cons {out : ℕ → BitAssignment n → ZMod 2} {i : GInstr} (h : NotHmr i)
    (O : Finset ℕ) (l : List GInstr) (v : ℕ) (β : BitAssignment n) :
    Aval out O (i :: l) v β = phv β i v + Aval out O l v (bstep β i) := by
  simp only [Aval, pre, writes_notHmr h, hmrVars_cons_notHmr h, brun, Bool.false_eq_true,
    if_false, add_assoc]

theorem outd_cons {out : ℕ → BitAssignment n → ZMod 2} {U : Finset ℕ} {i : GInstr}
    (h : NotHmr i) (O : Finset ℕ) (l : List GInstr) :
    outd out U O (i :: l) = outd out U O l := by
  funext σ δ
  simp only [outd, hmrVars_cons_notHmr h]

theorem ind_plain {out : ℕ → BitAssignment n → ZMod 2} {U : Finset ℕ} {i : GInstr}
    (h : NotHmr i) (hph : ∀ (β : BitAssignment n) v, phv β i v = 0) (O : Finset ℕ)
    (l : List GInstr) :
    ind out U O (i :: l) = fun σ β ↦ ind out U O l σ (bstep β i) := by
  funext σ β
  simp only [ind, Aval_cons h, hph, zero_add]

theorem ind_phase {out : ℕ → BitAssignment n → ZMod 2} {U : Finset ℕ} {i : GInstr}
    (h : NotHmr i) (hb : ∀ β : BitAssignment n, bstep β i = β) (w : ℕ) (hw : w ∈ U) (x : BitAssignment n → ZMod 2)
    (hph : ∀ β v, phv β i v = if w = v then x β else 0) (O : Finset ℕ) (l : List GInstr) :
    ind out U O (i :: l) =
      fun σ β ↦ (if σ w = 1 then 1 else 0) * x β + ind out U O l σ β := by
  funext σ β
  simp only [ind, Aval_cons h, hph, hb, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq U w (fun v ↦ (if σ v = 1 then 1 else 0) * x β), if_pos hw]

theorem Aval_hmr_self (out : ℕ → BitAssignment n → ZMod 2) (O : Finset ℕ) (q v : ℕ)
    (l : List GInstr) (β : BitAssignment n) :
    Aval out O (.base (.hmr q v) :: l) v β = 0 := by
  simp [Aval, pre, writes, hmrVars_cons]

theorem Aval_hmr_ne (out : ℕ → BitAssignment n → ZMod 2) (O : Finset ℕ) {q v w : ℕ} (hw : w ≠ v)
    (l : List GInstr) (β : BitAssignment n) :
    Aval out O (.base (.hmr q v) :: l) w β = Aval out (insert v O) l w (setW β q 0) := by
  have hwr : writes (.base (.hmr q v)) w = false := by simp [writes, Ne.symm hw]
  simp only [Aval, pre, hwr, Bool.false_eq_true, if_false, phv, zero_add, hmrVars_cons, brun,
    bstep, Finset.mem_insert, hw, false_or, List.mem_cons]

theorem outd_hmr (out : ℕ → BitAssignment n → ZMod 2) (U O : Finset ℕ) (q v : ℕ)
    (l : List GInstr) :
    outd out U O (.base (.hmr q v) :: l) = outd out U (insert v O) l := by
  funext σ δ
  simp only [outd, hmrVars_cons, Finset.mem_insert, List.mem_cons]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 2
  apply propext
  tauto

/-! ## Wires -/

theorem wire?_of_lt {k : ℕ} (hk : k < n) : wire? (n := n) k = some ⟨k, hk⟩ := by
  simp [wire?, hk]

theorem setW_eq_update (β : BitAssignment n) {k : ℕ} (hk : k < n) (x : ZMod 2) :
    setW β k x = Function.update β ⟨k, hk⟩ x := by
  funext i
  simp only [setW, Function.update_apply, Fin.ext_iff]

/-! ## Pieces with the suffix debt -/

section Pieces

variable (out : ℕ → BitAssignment n → ZMod 2) (U : Finset ℕ)

theorem notHmr_r (q : ℕ) : NotHmr (.base (.r q)) := fun _ _ h ↦ by cases h
theorem notHmr_x (q : ℕ) : NotHmr (.base (.x q)) := fun _ _ h ↦ by cases h
theorem notHmr_cx (c t : ℕ) : NotHmr (.base (.cx c t)) := fun _ _ h ↦ by cases h
theorem notHmr_ccx (a b t : ℕ) : NotHmr (.base (.ccx a b t)) := fun _ _ h ↦ by cases h
theorem notHmr_z (q : ℕ) : NotHmr (.base (.z q)) := fun _ _ h ↦ by cases h
theorem notHmr_cz (a c : ℕ) : NotHmr (.base (.cz a c)) := fun _ _ h ↦ by cases h
theorem notHmr_czIf (a c w : ℕ) : NotHmr (.base (.czIf a c w)) := fun _ _ h ↦ by cases h
theorem notHmr_condZ (q w : ℕ) : NotHmr (.condZ q w) := fun _ _ h ↦ by cases h
theorem notHmr_condCZ (a c w : ℕ) : NotHmr (.condCZ a c w) := fun _ _ h ↦ by cases h

theorem piece_r (q : ℕ) (l : List GInstr) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.base (.r q))) (VF out (.base (.r q) :: l))
      (fun β ↦ bstep β (.base (.r q))) (fun _ ↦ False) (ind out U O (.base (.r q) :: l))
      (ind out U O l) := by
  rw [ind_plain (notHmr_r q) (fun _ _ ↦ rfl)]
  have := clean_perm (soundNV_identity (n := n) (VF out (.base (.r q) :: l))) (ind out U O l)
  exact this

theorem piece_x (q : ℕ) (l : List GInstr) (hwf : q < n) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.base (.x q))) (VF out (.base (.x q) :: l))
      (fun β ↦ bstep β (.base (.x q))) (fun _ ↦ False) (ind out U O (.base (.x q) :: l))
      (ind out U O l) := by
  rw [ind_plain (notHmr_x q) (fun _ _ ↦ rfl)]
  have := clean_perm (soundNV_circuit (Circuit.X (⟨q, hwf⟩ : Wire n))
    (VF out (.base (.x q) :: l)) _ (eval_X _)) (ind out U O l)
  have he : ∀ β : BitAssignment n, bstep β (.base (.x q)) = xPerm (⟨q, hwf⟩ : Wire n) β := by
    intro β
    rw [xPerm_apply, bstep, setW_eq_update β hwf, getW_of_lt β hwf]
  simp only [GInstr.translate1, LP1Spec.translate1, wire?_of_lt hwf, he]
  exact this

theorem piece_cx (c t : ℕ) (l : List GInstr) (hc : c < n) (ht : t < n) (hct' : c ≠ t)
    (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.base (.cx c t))) (VF out (.base (.cx c t) :: l))
      (fun β ↦ bstep β (.base (.cx c t))) (fun _ ↦ False) (ind out U O (.base (.cx c t) :: l))
      (ind out U O l) := by
  rw [ind_plain (notHmr_cx c t) (fun _ _ ↦ rfl)]
  have hct : (⟨c, hc⟩ : Wire n) ≠ ⟨t, ht⟩ := by simp [hct']
  have := clean_perm (soundNV_circuit (Circuit.CNOT _ _ hct)
    (VF out (.base (.cx c t) :: l)) _ (eval_CNOT _ _ hct)) (ind out U O l)
  have he : ∀ β : BitAssignment n,
      bstep β (.base (.cx c t)) = cnotPerm (⟨c, hc⟩ : Wire n) ⟨t, ht⟩ β := by
    intro β
    rw [cnotPerm_apply_of_ne hct, bstep, setW_eq_update β ht, getW_of_lt β ht, getW_of_lt β hc]
  simp only [GInstr.translate1, LP1Spec.translate1, wire?_of_lt hc, wire?_of_lt ht, he]
  rw [dif_pos hct]
  exact this

theorem piece_ccx (a b t : ℕ) (l : List GInstr) (ha : a < n) (hb : b < n) (ht : t < n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.base (.ccx a b t)))
      (VF out (.base (.ccx a b t) :: l))
      (fun β ↦ bstep β (.base (.ccx a b t))) (fun _ ↦ False)
      (ind out U O (.base (.ccx a b t) :: l)) (ind out U O l) := by
  rw [ind_plain (notHmr_ccx a b t) (fun _ _ ↦ rfl)]
  have hh : (⟨a, ha⟩ : Wire n) ≠ ⟨b, hb⟩ ∧ (⟨a, ha⟩ : Wire n) ≠ ⟨t, ht⟩ ∧
      (⟨b, hb⟩ : Wire n) ≠ ⟨t, ht⟩ := by simp [hab, hat, hbt]
  have := clean_perm (soundNV_circuit (Circuit.TOFF _ _ _ hh.1 hh.2.1 hh.2.2)
    (VF out (.base (.ccx a b t) :: l)) _ (eval_TOFF _ _ _ hh.1 hh.2.1 hh.2.2)) (ind out U O l)
  have he : ∀ β : BitAssignment n, bstep β (.base (.ccx a b t)) =
      toffPerm (⟨a, ha⟩ : Wire n) ⟨b, hb⟩ ⟨t, ht⟩ β := by
    intro β
    rw [toffPerm_apply_of_ne hh, bstep, setW_eq_update β ht, getW_of_lt β ht,
      getW_of_lt β ha, getW_of_lt β hb]
  simp only [GInstr.translate1, LP1Spec.translate1, wire?_of_lt ha, wire?_of_lt hb,
    wire?_of_lt ht, he]
  rw [dif_pos hh]
  exact this

theorem piece_condZ (q w : ℕ) (l : List GInstr) (hq : q < n) (hw : w ∈ U) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.condZ q w)) (VF out (.condZ q w :: l))
      (fun β ↦ bstep β (.condZ q w)) (fun _ ↦ False) (ind out U O (.condZ q w :: l))
      (ind out U O l) := by
  rw [ind_phase (notHmr_condZ q w) (fun _ ↦ rfl) w hw (fun β ↦ getW β q)
    (fun β v ↦ by simp only [phv])]
  have h0 := qIfZ_realizes (n := n) w ⟨q, hq⟩ (ind out U O l)
  have h1 := realizesWithDebt_restrict h0 (S' := VF out (.condZ q w :: l)) (fun _ _ ↦ trivial)
    (fun _ _ _ _ he ↦ he)
  have hb : (fun β : BitAssignment n ↦ bstep β (.condZ q w)) = id := rfl
  simp only [GInstr.translate1, wire?_of_lt hq]
  rw [hb]
  refine realizesWithDebt_congr_in h1 ?_
  intro σ β _
  simp only [getW_of_lt β hq]

theorem piece_condCZ (a c w : ℕ) (l : List GInstr) (ha : a < n) (hc : c < n) (hac : a ≠ c)
    (hw : w ∈ U) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.condCZ a c w)) (VF out (.condCZ a c w :: l))
      (fun β ↦ bstep β (.condCZ a c w)) (fun _ ↦ False) (ind out U O (.condCZ a c w :: l))
      (ind out U O l) := by
  rw [ind_phase (notHmr_condCZ a c w) (fun _ ↦ rfl) w hw (fun β ↦ getW β a * getW β c)
    (fun β v ↦ by simp only [phv])]
  have hac' : (⟨a, ha⟩ : Wire n) ≠ ⟨c, hc⟩ := by simp [hac]
  have h0 := qIfCZ_realizes (n := n) w ⟨a, ha⟩ ⟨c, hc⟩ hac' (ind out U O l)
  have h1 := realizesWithDebt_restrict h0 (S' := VF out (.condCZ a c w :: l)) (fun _ _ ↦ trivial)
    (fun _ _ _ _ he ↦ he)
  have hb : (fun β : BitAssignment n ↦ bstep β (.condCZ a c w)) = id := rfl
  simp only [GInstr.translate1, wire?_of_lt ha, wire?_of_lt hc]
  rw [dif_pos hac', hb]
  refine realizesWithDebt_congr_in h1 ?_
  intro σ β _
  simp only [getW_of_lt β ha, getW_of_lt β hc]

theorem piece_czIf (a c w : ℕ) (l : List GInstr) (ha : a < n) (hc : c < n) (hac : a ≠ c)
    (hw : w ∈ U) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.base (.czIf a c w)))
      (VF out (.base (.czIf a c w) :: l))
      (fun β ↦ bstep β (.base (.czIf a c w))) (fun _ ↦ False)
      (ind out U O (.base (.czIf a c w) :: l)) (ind out U O l) := by
  rw [ind_phase (notHmr_czIf a c w) (fun _ ↦ rfl) w hw (fun β ↦ getW β a * getW β c)
    (fun β v ↦ by simp only [phv])]
  have hac' : (⟨a, ha⟩ : Wire n) ≠ ⟨c, hc⟩ := by simp [hac]
  have h0 := qIfCZ_realizes (n := n) w ⟨a, ha⟩ ⟨c, hc⟩ hac' (ind out U O l)
  have h1 := realizesWithDebt_restrict h0 (S' := VF out (.base (.czIf a c w) :: l))
    (fun _ _ ↦ trivial) (fun _ _ _ _ he ↦ he)
  have hb : (fun β : BitAssignment n ↦ bstep β (.base (.czIf a c w))) = id := rfl
  simp only [GInstr.translate1, LP1Spec.translate1, wire?_of_lt ha, wire?_of_lt hc]
  rw [dif_pos hac', hb]
  refine realizesWithDebt_congr_in h1 ?_
  intro σ β _
  simp only [getW_of_lt β ha, getW_of_lt β hc]

theorem setW_update_self (β : BitAssignment n) {q : ℕ} (hq : q < n) (x : ZMod 2) :
    setW (Function.update β ⟨q, hq⟩ x) q 0 = setW β q 0 := by
  rw [setW_eq_update _ hq, setW_eq_update _ hq, Function.update_idem]

theorem piece_hmr (q v : ℕ) (l : List GInstr) (hq : q < n) (hv : v ∈ U) (O : Finset ℕ) :
    RealizesWithDebt (GInstr.translate1 (n := n) (.base (.hmr q v)))
      (VF out (.base (.hmr q v) :: l))
      (fun β ↦ bstep β (.base (.hmr q v))) (fun w ↦ w = v)
      (ind out U O (.base (.hmr q v) :: l)) (ind out U (insert v O) l) := by
  set O' := insert v O with hO'
  let a : Wire n := ⟨q, hq⟩
  let f : BitAssignment n → ZMod 2 := fun β ↦ Aval out O' l v (setW β q 0)
  let ψ : Debt ℕ n := fun σ γ ↦ ∑ w ∈ U.erase v, (if σ w = 1 then 1 else 0) * Aval out O' l w γ
  have hf : ∀ β x, f (Function.update β a x) = f β := by
    intro β x
    simp only [f, a, setW_update_self β hq]
  have hψ : DebtIgnores (fun u ↦ u = v) ψ := by
    intro σ u val β hu
    subst hu
    simp only [ψ]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  have h0 := hmr_debt v a f hf ψ hψ
  have hS : ∀ β, VF out (.base (.hmr q v) :: l) β → β a = f β := by
    intro β hβ
    have hc := hβ.2.1
    simp only [hcond] at hc
    rw [← getW_of_lt β hq, hc]
    simp only [f, Aval, O', Finset.mem_insert, true_or, true_and]
    by_cases hin : v ∈ hmrVars l <;> simp [hin]
  have hinj : ∀ β β', β a = f β → β' a = f β' →
      Function.update β a 0 = Function.update β' a 0 → β = β' := by
    intro β β' hβ hβ' he
    have hr : f β = f β' := by
      rw [← hf β 0, ← hf β' 0, he]
    funext w
    by_cases hw : w = a
    · subst hw; rw [hβ, hβ', hr]
    · have := congrFun he w
      simpa [Function.update_of_ne hw] using this
  have h1 := realizesWithDebt_restrict h0 (S' := VF out (.base (.hmr q v) :: l))
    (fun β hβ ↦ hS β hβ) (fun β β' hβ hβ' he ↦ hinj β β' hβ hβ' he)
  have hb : ∀ β : BitAssignment n, bstep β (.base (.hmr q v)) = Function.update β a 0 := by
    intro β; rw [bstep, setW_eq_update β hq]
  simp only [GInstr.translate1, LP1Spec.translate1, wire?_of_lt hq, hb]
  refine realizesWithDebt_congr_out (realizesWithDebt_congr_in h1 ?_) ?_
  · intro σ β _
    simp only [ind, ψ]
    rw [← Finset.add_sum_erase U _ hv, Aval_hmr_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Aval_hmr_ne out O (Finset.ne_of_mem_erase hw), setW_eq_update β hq]
  · rintro σ γ ⟨β, -, rfl⟩
    simp only [ind, ψ, hmrDebt, f]
    rw [← Finset.add_sum_erase U _ hv, setW_update_self β hq, ← setW_eq_update β hq]

theorem piece_empty (P : DynamicCircuit ℕ n) (i : GInstr) (l : List GInstr)
    (hi : ∀ β : BitAssignment n, ¬ lok β i) (g : BitAssignment n → BitAssignment n)
    (wr : ℕ → Prop) (φ ψ : Debt ℕ n) :
    RealizesWithDebt P (VF out (i :: l)) g wr φ ψ :=
  realizes_empty P (fun β hβ ↦ hi β hβ.1) g wr φ ψ

theorem piece_andC (t a b : ℕ) (rest : List GInstr) (ha : a < n) (hb : b < n) (ht : t < n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (O : Finset ℕ) :
    RealizesWithDebt (DynamicCircuit.andCompute (⟨a, ha⟩ : Wire n) ⟨b, hb⟩ ⟨t, ht⟩
        (by simp [hat]) (by simp [hbt]))
      (VF out (.base (.r t) :: .base (.ccx a b t) :: rest))
      (fun β ↦ bstep (bstep β (.base (.r t))) (.base (.ccx a b t))) (fun _ ↦ False)
      (ind out U O (.base (.r t) :: .base (.ccx a b t) :: rest)) (ind out U O rest) := by
  rw [ind_plain (notHmr_r t) (fun _ _ ↦ rfl), ind_plain (notHmr_ccx a b t) (fun _ _ ↦ rfl)]
  have hh : (⟨a, ha⟩ : Wire n) ≠ ⟨b, hb⟩ ∧ (⟨a, ha⟩ : Wire n) ≠ ⟨t, ht⟩ ∧
      (⟨b, hb⟩ : Wire n) ≠ ⟨t, ht⟩ := by simp [hab, hat, hbt]
  have hS : ∀ β, VF out (.base (.r t) :: .base (.ccx a b t) :: rest) β →
      β (⟨t, ht⟩ : Wire n) = 0 := by
    intro β hβ
    have := hβ.1
    simp only [lok] at this
    rwa [getW_of_lt β ht] at this
  have := clean_perm (soundNV_andC _ _ _ hh.1 hh.2.1 hh.2.2 _ hS) (ind out U O rest)
  have he : ∀ β : BitAssignment n, bstep (bstep β (.base (.r t))) (.base (.ccx a b t)) =
      toffPerm (⟨a, ha⟩ : Wire n) ⟨b, hb⟩ ⟨t, ht⟩ β := by
    intro β
    change bstep β (.base (.ccx a b t)) = _
    rw [toffPerm_apply_of_ne hh, bstep, setW_eq_update β ht, getW_of_lt β ht,
      getW_of_lt β ha, getW_of_lt β hb]
  simp only [he]
  exact this

/-- sequential step: a head piece followed by the suffix -/
theorem seq_step {P : DynamicCircuit ℕ n} {i : GInstr} {l : List GInstr} {O O' : Finset ℕ}
    {W : ℕ → Prop}
    (hP : RealizesWithDebt P (VF out (i :: l)) (fun β ↦ bstep β i) W (ind out U O (i :: l))
      (ind out U O' l))
    (hW : ∀ v, W v → v ∈ hmrVars (i :: l))
    (hl : RealizesWithDebt (translateG l) (VF out l) (brun l) (fun v ↦ v ∈ hmrVars l)
      (ind out U O' l) (outd out U O' l))
    (hinj : ∀ β β', VF out l β → VF out l β' → brun l β = brun l β' → β = β')
    (hout : outd out U O' l = outd out U O (i :: l)) :
    RealizesWithDebt (.seq P (translateG l)) (VF out (i :: l)) (brun (i :: l))
      (fun v ↦ v ∈ hmrVars (i :: l)) (ind out U O (i :: l)) (outd out U O (i :: l)) := by
  have h := realizesWithDebt_seq hP hl (fun β hβ ↦ hβ.2.2) hinj
  rw [hout] at h
  refine realizesWithDebt_mono_wr h ?_
  intro v hv
  rcases hv with h | h
  · exact hW v h
  · exact mem_hmrVars_cons_of_mem h

/-- sequential step for the paired `R t ; CCX a b t` -/
theorem seq_step2 {P : DynamicCircuit ℕ n} {i j : GInstr} {l : List GInstr} {O : Finset ℕ}
    (hi : NotHmr i) (hj : NotHmr j)
    (hP : RealizesWithDebt P (VF out (i :: j :: l)) (fun β ↦ bstep (bstep β i) j) (fun _ ↦ False)
      (ind out U O (i :: j :: l)) (ind out U O l))
    (hl : RealizesWithDebt (translateG l) (VF out l) (brun l) (fun v ↦ v ∈ hmrVars l)
      (ind out U O l) (outd out U O l))
    (hinj : ∀ β β', VF out l β → VF out l β' → brun l β = brun l β' → β = β') :
    RealizesWithDebt (.seq P (translateG l)) (VF out (i :: j :: l)) (brun (i :: j :: l))
      (fun v ↦ v ∈ hmrVars (i :: j :: l)) (ind out U O (i :: j :: l))
      (outd out U O (i :: j :: l)) := by
  have h := realizesWithDebt_seq hP hl (fun β hβ ↦ hβ.2.2.2.2) hinj
  rw [outd_cons hi, outd_cons hj]
  refine realizesWithDebt_mono_wr h ?_
  intro v hv
  rcases hv with h | h
  · exact h.elim
  · rw [hmrVars_cons_notHmr hi, hmrVars_cons_notHmr hj]; exact h

end Pieces

/-! ## The translation rule, unpaired form -/

theorem andComputeOf?_some {t a b t₂ : ℕ} {C : DynamicCircuit ℕ n}
    (h : andComputeOf? (n := n) t a b t₂ = some C) : t = t₂ := by
  unfold andComputeOf? at h
  by_cases ht : t = t₂
  · exact ht
  · rw [if_neg ht] at h; cases h

theorem andUncomputeOf?_some {q v a c v₂ : ℕ} {C : DynamicCircuit ℕ n}
    (h : andUncomputeOf? (n := n) q v a c v₂ = some C) :
    v = v₂ ∧ ∃ (q' a' c' : Wire n) (hh : a' ≠ c' ∧ a' ≠ q' ∧ c' ≠ q'),
      wire? (n := n) q = some q' ∧ wire? (n := n) a = some a' ∧ wire? (n := n) c = some c' ∧
      C = DynamicCircuit.andUncompute v a' c' q' hh.1 := by
  unfold andUncomputeOf? at h
  by_cases hv : v = v₂
  · rw [if_pos hv] at h
    refine ⟨hv, ?_⟩
    rcases hq : wire? (n := n) q with _ | q' <;> rcases ha : wire? (n := n) a with _ | a' <;>
      rcases hc : wire? (n := n) c with _ | c' <;> simp only [hq, ha, hc] at h <;>
      try (simp at h; done)
    by_cases hh : a' ≠ c' ∧ a' ≠ q' ∧ c' ≠ q'
    · rw [dif_pos hh] at h
      cases h
      exact ⟨q', a', c', hh, rfl, rfl, rfl, rfl⟩
    · rw [dif_neg hh] at h; cases h
  · rw [if_neg hv] at h; cases h

theorem translateGFrom_czIf (a c w : ℕ) (k : GInstr) (rest : List GInstr) :
    translateGFrom (n := n) (.base (.czIf a c w)) (k :: rest) =
      .seq (GInstr.translate1 (.base (.czIf a c w))) (translateGFrom k rest) := by
  rw [translateGFrom]
  rfl

/-- Outside the paired `R t ; CCX a b t`, the translation of `i :: j :: rest` has the `wp` of
`translate1 i` followed by the translation of `j :: rest`. -/
theorem wp_unpaired (i j : GInstr) (rest : List GInstr)
    (hpair : ¬ ∃ t a b, i = .base (.r t) ∧ j = .base (.ccx a b t))
    (Θ : CQAssertion (Store ℕ) (2 ^ n)) :
    wp (translateG (n := n) (i :: j :: rest)).compile Θ =
      wp (DynamicCircuit.seq (GInstr.translate1 i) (translateG (j :: rest))).compile Θ := by
  cases hp : pairHead? (n := n) i j with
  | none =>
    simp only [translateG, translateGFrom, hp]
  | some C =>
    cases i with
    | base k =>
      cases k with
      | r t =>
        cases j with
        | base k' =>
          cases k' with
          | ccx a b t₂ =>
            have ht := andComputeOf?_some (n := n) (by simpa [pairHead?] using hp)
            subst ht
            exact absurd ⟨t, a, b, rfl, rfl⟩ hpair
          | _ => simp [pairHead?] at hp
        | _ => simp [pairHead?] at hp
      | hmr q v =>
        cases j with
        | base k' =>
          cases k' with
          | czIf a c v₂ =>
            obtain ⟨hv, q', a', c', hh, hq, ha, hc, hC⟩ :=
              andUncomputeOf?_some (n := n) (by simpa [pairHead?] using hp)
            subst hv
            have h1 : GInstr.translate1 (n := n) (.base (.hmr q v)) = hmrDeferred v q' := by
              simp only [GInstr.translate1, LP1Spec.translate1, hq]
            have h2 : GInstr.translate1 (n := n) (.base (.czIf a c v)) =
                .qIf (fun σ ↦ σ v = 1) (.circuit (czCirc a' c' hh.1)) .identity := by
              simp only [GInstr.translate1, LP1Spec.translate1, ha, hc, dif_pos hh.1]
            cases rest with
            | nil =>
              simp only [translateG, translateGFrom, hp, h1, h2, hC]
              exact wp_andU_split v a' c' q' hh.1 Θ
            | cons k rest' =>
              simp only [translateG, translateGFrom_czIf, h1, h2]
              simp only [translateGFrom, hp, hC]
              simp only [DynamicCircuit.compile_seq, wp_qSeq]
              rw [wp_andU_split v a' c' q' hh.1]
              rfl
          | _ => simp [pairHead?] at hp
        | _ => simp [pairHead?] at hp
      | _ => simp [pairHead?] at hp
    | _ => simp [pairHead?] at hp

/-! ## The induction -/

theorem wf_cons {i : GInstr} {l : List GInstr} (h : wfG n (i :: l) = true) :
    i.wellFormed n = true ∧ wfG n l = true := by
  simpa [wfG, List.all_cons] using h

theorem condVars_mem_cons_of_mem {i : GInstr} {l : List GInstr} {v : ℕ} (h : v ∈ condVars l) :
    v ∈ condVars (i :: l) := by
  rw [condVars_cons]
  cases i with
  | base k => cases k <;> simp [h]
  | _ => simp [h]

/-- all variables of `l` are in `U` -/
def UOK (U : Finset ℕ) (l : List GInstr) : Prop :=
  ∀ v, v ∈ hmrVars l ∨ v ∈ condVars l → v ∈ U

theorem UOK_tail {U : Finset ℕ} {i : GInstr} {l : List GInstr} (h : UOK U (i :: l)) : UOK U l :=
  fun v hv ↦ h v (hv.imp mem_hmrVars_cons_of_mem condVars_mem_cons_of_mem)

section Induction

variable (out : ℕ → BitAssignment n → ZMod 2) (U : Finset ℕ)

theorem core_nil (O : Finset ℕ) :
    RealizesWithDebt (translateG (n := n) []) (VF out []) (brun []) (fun v ↦ v ∈ hmrVars [])
      (ind out U O []) (outd out U O []) := by
  have h := clean_perm (soundNV_identity (n := n) (VF out [])) (outd out U O [])
  have e : ind out U O [] = outd out U O [] := by
    funext σ γ
    simp [ind, outd, Aval, pre, hmrVars, brun]
  rw [e]
  exact realizesWithDebt_mono_wr h (fun v hv ↦ hv.elim)

theorem core_single (i : GInstr) (l : List GInstr) (hwf : wfG n (i :: l) = true)
    (hU : UOK U (i :: l))
    (IH : ∀ O, RealizesWithDebt (translateG l) (VF out l) (brun l) (fun v ↦ v ∈ hmrVars l)
      (ind out U O l) (outd out U O l)) (O : Finset ℕ) :
    RealizesWithDebt (.seq (GInstr.translate1 i) (translateG l)) (VF out (i :: l))
      (brun (i :: l)) (fun v ↦ v ∈ hmrVars (i :: l)) (ind out U O (i :: l))
      (outd out U O (i :: l)) := by
  obtain ⟨hwi, hwl⟩ := wf_cons hwf
  have hinj := brun_inj out l hwl
  cases i with
  | base k =>
    cases k with
    | r q =>
      exact seq_step out U (piece_r out U q l O) (fun _ h ↦ h.elim) (IH O) hinj
        (outd_cons (notHmr_r q) O l).symm
    | x q =>
      simp only [GInstr.wellFormed, KInstr.wellFormed, decide_eq_true_eq] at hwi
      exact seq_step out U (piece_x out U q l hwi O) (fun _ h ↦ h.elim) (IH O) hinj
        (outd_cons (notHmr_x q) O l).symm
    | cx c t =>
      simp only [GInstr.wellFormed, KInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hwi
      exact seq_step out U (piece_cx out U c t l hwi.1.1 hwi.1.2 hwi.2 O) (fun _ h ↦ h.elim)
        (IH O) hinj (outd_cons (notHmr_cx c t) O l).symm
    | ccx a b t =>
      simp only [GInstr.wellFormed, KInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hwi
      obtain ⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hab⟩, hat⟩, hbt⟩ := hwi
      exact seq_step out U (piece_ccx out U a b t l ha hb ht hab hat hbt O) (fun _ h ↦ h.elim)
        (IH O) hinj (outd_cons (notHmr_ccx a b t) O l).symm
    | z q => exact piece_empty out _ (.base (.z q)) l (fun _ h ↦ h) _ _ _ _
    | cz a c => exact piece_empty out _ (.base (.cz a c)) l (fun _ h ↦ h) _ _ _ _
    | hmr q v =>
      simp only [GInstr.wellFormed, KInstr.wellFormed, decide_eq_true_eq] at hwi
      have hvU : v ∈ U := hU v (Or.inl (by simp [hmrVars_cons]))
      exact seq_step out U (piece_hmr out U q v l hwi hvU O)
        (fun w hw ↦ by subst hw; simp [hmrVars_cons]) (IH (insert v O)) hinj
        (outd_hmr out U O q v l).symm
    | czIf a c w =>
      simp only [GInstr.wellFormed, KInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hwi
      have hwU : w ∈ U := hU w (Or.inr (by simp [condVars_cons]))
      exact seq_step out U (piece_czIf out U a c w l hwi.1.1 hwi.1.2 hwi.2 hwU O)
        (fun _ h ↦ h.elim) (IH O) hinj (outd_cons (notHmr_czIf a c w) O l).symm
  | condZ q w =>
    simp only [GInstr.wellFormed, decide_eq_true_eq] at hwi
    have hwU : w ∈ U := hU w (Or.inr (by simp [condVars_cons]))
    exact seq_step out U (piece_condZ out U q w l hwi hwU O) (fun _ h ↦ h.elim) (IH O) hinj
      (outd_cons (notHmr_condZ q w) O l).symm
  | condCZ a c w =>
    simp only [GInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at hwi
    have hwU : w ∈ U := hU w (Or.inr (by simp [condVars_cons]))
    exact seq_step out U (piece_condCZ out U a c w l hwi.1.1 hwi.1.2 hwi.2 hwU O)
      (fun _ h ↦ h.elim) (IH O) hinj (outd_cons (notHmr_condCZ a c w) O l).symm

theorem core : ∀ (k : ℕ) (l : List GInstr), l.length ≤ k → wfG n l = true → UOK U l →
    ∀ O, RealizesWithDebt (translateG l) (VF out l) (brun l) (fun v ↦ v ∈ hmrVars l)
      (ind out U O l) (outd out U O l)
  | 0, [], _, _, _, O => core_nil out U O
  | 0, _ :: _, hlen, _, _, _ => absurd hlen (by simp)
  | k + 1, [], _, _, _, O => core_nil out U O
  | k + 1, i :: l, hlen, hwf, hU, O => by
    have IH := core k l (by simp at hlen; omega) (wf_cons hwf).2 (UOK_tail hU)
    cases l with
    | nil => exact realizes_of_wp_eq (fun Θ ↦ rfl) (core_single out U i [] hwf hU IH O)
    | cons j rest =>
      by_cases hpair : ∃ t a b, i = .base (.r t) ∧ j = .base (.ccx a b t)
      · obtain ⟨t, a, b, rfl, rfl⟩ := hpair
        obtain ⟨-, hw2⟩ := wf_cons hwf
        obtain ⟨hw2, hw3⟩ := wf_cons hw2
        simp only [GInstr.wellFormed, KInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hw2
        obtain ⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hab⟩, hat⟩, hbt⟩ := hw2
        have IH2 := core k rest (by simp at hlen; omega) hw3 (UOK_tail (UOK_tail hU))
        have hh : (⟨a, ha⟩ : Wire n) ≠ ⟨t, ht⟩ ∧ (⟨b, hb⟩ : Wire n) ≠ ⟨t, ht⟩ ∧
            (⟨a, ha⟩ : Wire n) ≠ ⟨b, hb⟩ := by simp [hab, hat, hbt]
        have hac : andComputeOf? (n := n) t a b t =
            some (DynamicCircuit.andCompute (⟨a, ha⟩ : Wire n) ⟨b, hb⟩ ⟨t, ht⟩
              (by simp [hat]) (by simp [hbt])) := by
          simp only [andComputeOf?, if_true, wire?_of_lt ha, wire?_of_lt hb, wire?_of_lt ht,
            dif_pos hh]
        have hT : ∀ Θ,
            wp (translateG (n := n) (.base (.r t) :: .base (.ccx a b t) :: rest)).compile Θ =
            wp (DynamicCircuit.seq (DynamicCircuit.andCompute (⟨a, ha⟩ : Wire n) ⟨b, hb⟩ ⟨t, ht⟩
              (by simp [hat]) (by simp [hbt])) (translateG rest)).compile Θ := by
          intro Θ
          cases rest with
          | nil => simp only [translateG, translateGFrom, pairHead?, hac]; rfl
          | cons k' rest' => simp only [translateG, translateGFrom, pairHead?, hac]
        exact realizes_of_wp_eq hT (seq_step2 out U (notHmr_r t) (notHmr_ccx a b t)
          (piece_andC out U t a b rest ha hb ht hab hat hbt O) (IH2 O) (brun_inj out rest hw3))
      · exact realizes_of_wp_eq (wp_unpaired i j rest hpair)
          (core_single out U i (j :: rest) hwf hU IH O)

end Induction

/-! ## The general chain theorem -/

/-- **General chain theorem with measurement-time debts** (statement of
`G5P1Spec.Chain.chain_meas`). -/
theorem chain_meas_core {n : ℕ} (l : List GInstr) (out : ℕ → BitAssignment n → ZMod 2)
    (S : BitAssignment n → Prop) (hwf : wfG n l = true)
    (hS : ∀ β, S β → validG l out β = true) :
    RealizesWithDebt (translateG (n := n) l) S (runG l) (wrG l) (extDebt l) (outDebt l out) ∧
      (∀ β β', S β → S β' → runG l β = runG l β' → β = β') := by
  let U := Finset.range (varBound l)
  have hU : UOK U l := by
    rintro v (h | h)
    · exact Finset.mem_range.mpr (lt_varBound_hmr h)
    · exact Finset.mem_range.mpr (lt_varBound_cond h)
  have h0 := core out U l.length l le_rfl hwf hU ∅
  have hinj := brun_inj out l hwf
  rw [runG_eq]
  refine ⟨?_, fun β β' hβ hβ' he ↦
    hinj β β' (validG_VF l out β (hS β hβ)) (validG_VF l out β' (hS β' hβ')) he⟩
  have h1 := realizesWithDebt_restrict h0 (S' := S) (fun β hβ ↦ validG_VF l out β (hS β hβ))
    hinj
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

end G5P1Proof
