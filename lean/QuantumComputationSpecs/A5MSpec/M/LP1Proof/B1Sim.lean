/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step (b) for B1 — a checked symbolic simulator of the classical run. A wire value is an affine form
over GF(2): a list of atom indices, its value is the sum of the atom values. Atoms are given by a
table `T`: an input bit `inp w`, the constant `one`, or a product `mul f g` of two forms over
earlier atoms. `runC T cs (σ, k)` runs the codes `cs` symbolically and checks, at every piece, the
side condition of `okL` syntactically. `runC_sound`: a successful run gives `okL` and the value of
every wire after the run.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Debt

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof.B1

open LP1Spec LP1Proof

/-- Atom definitions. -/
inductive AD where
  | inp (w : ℕ)
  | one
  | mul (f g : List ℕ)
  deriving DecidableEq, Repr

/-- Toggle an index in a sorted list. -/
def tog (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | h :: t => if k < h then k :: h :: t else if k = h then t else h :: tog k t

/-- Sum of two forms. -/
def fx (f g : List ℕ) : List ℕ := f.foldr tog g

/-- Indices read by an atom definition. -/
def AD.idx : AD → List ℕ
  | .mul f g => f ++ g
  | _ => []

/-- Value of an atom definition, given the values of the atoms. -/
def dv (β : BitAssignment 108) (val : ℕ → ZMod 2) : AD → ZMod 2
  | .inp w => if h : w < 108 then β ⟨w, h⟩ else 0
  | .one => 1
  | .mul f g => (f.map val).sum * (g.map val).sum

def valsAux (β : BitAssignment 108) : List (ZMod 2) → List AD → List (ZMod 2)
  | acc, [] => acc
  | acc, d :: ds => valsAux β (acc ++ [dv β (fun j ↦ acc.getD j 0) d]) ds

/-- Value of atom `k` on the input `β`. -/
def av (T : List AD) (β : BitAssignment 108) (k : ℕ) : ZMod 2 := (valsAux β [] T).getD k 0

/-- Value of a form. -/
def fev (T : List AD) (β : BitAssignment 108) (f : List ℕ) : ZMod 2 := (f.map (av T β)).sum

theorem z2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

theorem dv_congr (β : BitAssignment 108) (v v' : ℕ → ZMod 2) (d : AD)
    (h : ∀ j ∈ d.idx, v j = v' j) : dv β v d = dv β v' d := by
  cases d with
  | inp w => rfl
  | one => rfl
  | mul f g =>
    simp only [dv]
    have hf : f.map v = f.map v' :=
      List.map_congr_left fun j hj ↦ h j (List.mem_append_left _ hj)
    have hg : g.map v = g.map v' :=
      List.map_congr_left fun j hj ↦ h j (List.mem_append_right _ hj)
    rw [hf, hg]

theorem valsAux_prefix (β : BitAssignment 108) : ∀ (ds : List AD) (acc : List (ZMod 2)),
    ∃ r, valsAux β acc ds = acc ++ r
  | [], acc => ⟨[], by simp [valsAux]⟩
  | d :: ds, acc => by
      obtain ⟨r, hr⟩ := valsAux_prefix β ds (acc ++ [dv β (fun j ↦ acc.getD j 0) d])
      exact ⟨[dv β (fun j ↦ acc.getD j 0) d] ++ r, by rw [valsAux, hr, List.append_assoc]⟩

theorem getD_append_lt (l r : List (ZMod 2)) (j : ℕ) (h : j < l.length) :
    (l ++ r).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem valsAux_get (β : BitAssignment 108) : ∀ (ds : List AD) (acc : List (ZMod 2)) (i : ℕ)
    (d : AD), ds[i]? = some d → (∀ j ∈ d.idx, j < acc.length + i) →
    (valsAux β acc ds).getD (acc.length + i) 0 =
      dv β (fun j ↦ (valsAux β acc ds).getD j 0) d
  | [], _, _, _, h, _ => by simp at h
  | d' :: ds, acc, 0, d, h, hidx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      obtain ⟨r, hr⟩ := valsAux_prefix β ds (acc ++ [dv β (fun j ↦ acc.getD j 0) d'])
      rw [valsAux, hr]
      have e1 : (acc ++ [dv β (fun j ↦ acc.getD j 0) d'] ++ r).getD (acc.length + 0) 0 =
          dv β (fun j ↦ acc.getD j 0) d' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right]
      rw [e1]
      apply dv_congr
      intro j hj
      have hj' := hidx j hj
      rw [List.append_assoc, getD_append_lt _ _ _ (by omega)]
  | d' :: ds, acc, i + 1, d, h, hidx => by
      simp only [List.getElem?_cons_succ] at h
      have := valsAux_get β ds (acc ++ [dv β (fun j ↦ acc.getD j 0) d']) i d h
        (by intro j hj; have := hidx j hj; simp; omega)
      rw [valsAux]
      simp only [List.length_append, List.length_singleton] at this
      rw [show acc.length + (i + 1) = acc.length + 1 + i by omega]
      exact this

theorem av_spec (T : List AD) (β : BitAssignment 108) (k : ℕ) (d : AD) (h : T[k]? = some d)
    (hidx : ∀ j ∈ d.idx, j < k) : av T β k = dv β (av T β) d := by
  have := valsAux_get β T [] k d h (by simpa using hidx)
  simp only [List.length_nil, Nat.zero_add] at this
  exact this

theorem fev_nil (T : List AD) (β : BitAssignment 108) : fev T β [] = 0 := rfl

theorem fev_append (T : List AD) (β : BitAssignment 108) (f g : List ℕ) :
    fev T β (f ++ g) = fev T β f + fev T β g := by
  simp [fev]

theorem fev_cons (T : List AD) (β : BitAssignment 108) (k : ℕ) (f : List ℕ) :
    fev T β (k :: f) = av T β k + fev T β f := by
  simp [fev]

theorem fev_tog (T : List AD) (β : BitAssignment 108) (k : ℕ) : ∀ l : List ℕ,
    fev T β (tog k l) = av T β k + fev T β l
  | [] => by simp [tog, fev]
  | h :: t => by
      unfold tog
      split_ifs with h1 h2
      · rfl
      · subst h2
        rw [fev_cons, ← add_assoc, z2_add_self, zero_add]
      · rw [fev_cons, fev_cons, fev_tog T β k t]; ring

theorem fev_fx (T : List AD) (β : BitAssignment 108) : ∀ f g : List ℕ,
    fev T β (fx f g) = fev T β f + fev T β g
  | [], g => by simp [fx, fev]
  | a :: f, g => by
      have ih := fev_fx T β f g
      simp only [fx, List.foldr_cons] at ih ⊢
      rw [fev_tog, ih, fev_cons]; ring

/-! ## Symbolic states -/

def gs (σ : List (List ℕ)) (w : ℕ) : List ℕ := σ.getD w []
def ss (σ : List (List ℕ)) (w : ℕ) (f : List ℕ) : List (List ℕ) := σ.set w f

theorem gs_ss (σ : List (List ℕ)) (w w' : ℕ) (f : List ℕ) (hw : w < σ.length) :
    gs (ss σ w f) w' = if w' = w then f else gs σ w' := by
  unfold gs ss
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : w' = w
  · subst h; simp [hw]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- Relation between a symbolic state and a bit assignment. -/
def Rel (T : List AD) (β₀ : BitAssignment 108) (σ : List (List ℕ)) (β : BitAssignment 108) :
    Prop :=
  σ.length = 108 ∧ ∀ w : Fin 108, β w = fev T β₀ (gs σ w)

/-- Record wire of a record variable (`c0` bit `v - 81`). -/
def recW (v : ℕ) : ℕ :=
  [79, 98, 97, 67, 83, 96, 95, 94, 60, 62, 61, 66, 65, 99, 75, 59, 58, 56, 102, 103, 54, 104,
    105].getD (v - 81) 0

/-- One checked symbolic step. -/
def ck (T : List AD) (k : ℕ) (σ : List (List ℕ)) : Cd → Option (List (List ℕ) × ℕ)
  | .cx c t => if c < 108 ∧ t < 108 ∧ c ≠ t then some (ss σ t (fx (gs σ c) (gs σ t)), k) else none
  | .x q => if q < 108 ∧ T[108]? = some .one then some (ss σ q (tog 108 (gs σ q)), k) else none
  | .ac c₁ c₂ a =>
      if c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a ∧ gs σ a = [] ∧
          T[k]? = some (.mul (gs σ c₁) (gs σ c₂)) ∧ (∀ j ∈ gs σ c₁ ++ gs σ c₂, j < k) then
        some (ss σ a [k], k + 1)
      else none
  | .au c₁ c₂ a =>
      match gs σ a with
      | [j] =>
          if c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a ∧
              T[j]? = some (.mul (gs σ c₁) (gs σ c₂)) ∧ (∀ i ∈ gs σ c₁ ++ gs σ c₂, i < j) then
            some (ss σ a [], k)
          else none
      | _ => none
  | .hm v a =>
      if a < 108 ∧ 81 ≤ v ∧ v < 104 ∧ gs σ a = [recW v] ∧ (List.range 25).all (fun w ↦ gs σ w == [w]) = true then some (ss σ a [], k)
      else none

/-- Checked symbolic run. -/
def runC (T : List AD) : List Cd → List (List ℕ) × ℕ → Option (List (List ℕ) × ℕ)
  | [], s => some s
  | c :: cs, (σ, k) =>
      match ck T k σ c with
      | some s' => runC T cs s'
      | none => none

theorem ck_sound (T : List AD) (β₀ : BitAssignment 108) (R : ℕ → BitAssignment 108 → ZMod 2)
    (hR : ∀ v (β : BitAssignment 108), 81 ≤ v → v < 104 →
      (∀ w : Fin 108, w.val < 25 → β w = fev T β₀ [w.val]) → R v β = fev T β₀ [recW v])
    (c : Cd) (k k' : ℕ) (σ σ' : List (List ℕ)) (β : BitAssignment 108)
    (h : ck T k σ c = some (σ', k')) (hr : Rel T β₀ σ β) :
    (toPc c).ok R cst β ∧ Rel T β₀ σ' ((toPc c).map β) := by
  obtain ⟨hl, hv⟩ := hr
  cases c with
  | cx c t =>
    simp only [ck] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [toPc, dif_pos hc]
    refine ⟨trivial, by simp [ss, hl], fun w ↦ ?_⟩
    simp only [Pc.map]
    rw [cnotPerm_apply_of_ne (fun e ↦ hc.2.2 (congrArg Fin.val e)), gs_ss _ _ _ _ (by omega)]
    by_cases hw : w.val = t
    · have hw' : w = ⟨t, hc.2.1⟩ := Fin.ext hw
      subst hw'
      rw [Function.update_self, if_pos rfl, fev_fx, hv, hv ⟨c, hc.1⟩]; ring
    · rw [Function.update_of_ne (fun e ↦ hw (congrArg Fin.val e)), if_neg hw, hv]
  | x q =>
    simp only [ck] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [toPc, dif_pos hc.1]
    refine ⟨trivial, by simp [ss, hl], fun w ↦ ?_⟩
    simp only [Pc.map, xPerm_apply]
    rw [gs_ss _ _ _ _ (by omega)]
    by_cases hw : w.val = q
    · have hw' : w = ⟨q, hc.1⟩ := Fin.ext hw
      subst hw'
      rw [Function.update_self, if_pos rfl, fev_tog, hv, av_spec T β₀ 108 .one hc.2 (by simp [AD.idx])]
      simp only [dv]; ring
    · rw [Function.update_of_ne (fun e ↦ hw (congrArg Fin.val e)), if_neg hw, hv]
  | ac c₁ c₂ a =>
    simp only [ck] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
    have hc' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a :=
      ⟨h1, h2, h3, h4, h5, h6⟩
    rw [toPc, dif_pos hc']
    have hk : av T β₀ k = fev T β₀ (gs σ c₁) * fev T β₀ (gs σ c₂) := by
      rw [av_spec T β₀ k _ h8 (by simpa [AD.idx] using h9)]; rfl
    refine ⟨?_, by simp [ss, hl], fun w ↦ ?_⟩
    · show β ⟨a, h3⟩ = 0
      rw [hv]; simp only [h7, fev_nil]
    simp only [Pc.map]
    rw [toffPerm_apply_of_ne ⟨fun e ↦ h4 (congrArg Fin.val e),
      fun e ↦ h5 (congrArg Fin.val e), fun e ↦ h6 (congrArg Fin.val e)⟩,
      gs_ss _ _ _ _ (by omega)]
    by_cases hw : w.val = a
    · have hw' : w = ⟨a, h3⟩ := Fin.ext hw
      subst hw'
      rw [Function.update_self, if_pos rfl, hv, hv ⟨c₁, h1⟩, hv ⟨c₂, h2⟩]
      simp only [h7, fev_cons, fev_nil, hk]; ring
    · rw [Function.update_of_ne (fun e ↦ hw (congrArg Fin.val e)), if_neg hw, hv]
  | au c₁ c₂ a =>
    simp only [ck] at h
    split at h
    · rename_i j hj
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩ := hc
      have hc' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a :=
        ⟨h1, h2, h3, h4, h5, h6⟩
      have hval : β ⟨a, h3⟩ = β ⟨c₁, h1⟩ * β ⟨c₂, h2⟩ := by
        rw [hv, hv ⟨c₁, h1⟩, hv ⟨c₂, h2⟩]
        simp only [hj, fev_cons, fev_nil, add_zero]
        rw [av_spec T β₀ j _ h8 (by simpa [AD.idx] using h9)]
        rfl
      rw [toPc, dif_pos hc']
      refine ⟨hval, by simp [ss, hl], fun w ↦ ?_⟩
      simp only [Pc.map]
      rw [toffPerm_apply_of_ne ⟨fun e ↦ h4 (congrArg Fin.val e),
        fun e ↦ h5 (congrArg Fin.val e), fun e ↦ h6 (congrArg Fin.val e)⟩,
        gs_ss _ _ _ _ (by omega)]
      by_cases hw : w.val = a
      · have hw' : w = ⟨a, h3⟩ := Fin.ext hw
        subst hw'
        rw [Function.update_self, if_pos rfl, hval, z2_add_self, fev_nil]
      · rw [Function.update_of_ne (fun e ↦ hw (congrArg Fin.val e)), if_neg hw, hv]
    · simp at h
  | hm v a =>
    simp only [ck] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, hv1, hv2, h2, h3⟩ := hc
    have hy : ∀ w < 25, gs σ w = [w] := by
      intro w hw
      have := List.all_eq_true.mp h3 w (List.mem_range.mpr hw)
      simpa using this
    rw [toPc, dif_pos h1]
    refine ⟨?_, by simp [ss, hl], fun w ↦ ?_⟩
    · show β ⟨a, h1⟩ = R v β + cst v
      rw [hv, cst, add_zero]
      simp only [h2]
      refine (hR v β hv1 hv2 fun w hw ↦ ?_).symm
      rw [hv, hy w.val hw]
    simp only [Pc.map]
    rw [gs_ss _ _ _ _ (by omega)]
    by_cases hw : w.val = a
    · have hw' : w = ⟨a, h1⟩ := Fin.ext hw
      subst hw'
      rw [Function.update_self, if_pos rfl, fev_nil]
    · rw [Function.update_of_ne (fun e ↦ hw (congrArg Fin.val e)), if_neg hw, hv]

theorem runC_sound (T : List AD) (β₀ : BitAssignment 108) (R : ℕ → BitAssignment 108 → ZMod 2)
    (hR : ∀ v (β : BitAssignment 108), 81 ≤ v → v < 104 →
      (∀ w : Fin 108, w.val < 25 → β w = fev T β₀ [w.val]) → R v β = fev T β₀ [recW v]) :
    ∀ (cs : List Cd) (k k' : ℕ) (σ σ' : List (List ℕ)) (β : BitAssignment 108),
      runC T cs (σ, k) = some (σ', k') → Rel T β₀ σ β →
      okL R cst (cs.map toPc) β ∧ Rel T β₀ σ' (runL (cs.map toPc) β)
  | [], k, k', σ, σ', β, h, hr => by
      simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, hr⟩
  | c :: cs, k, k', σ, σ', β, h, hr => by
      simp only [runC] at h
      split at h
      · rename_i s' hs
        obtain ⟨σ₁, k₁⟩ := s'
        have h1 := ck_sound T β₀ R hR c k k₁ σ σ₁ β hs hr
        have h2 := runC_sound T β₀ R hR cs k₁ k' σ₁ σ' _ h h1.2
        exact ⟨⟨h1.1, h2.1⟩, h2.2⟩
      · simp at h

theorem runC_append (T : List AD) (l₁ l₂ : List Cd) (s s₁ s₂ : List (List ℕ) × ℕ)
    (h₁ : runC T l₁ s = some s₁) (h₂ : runC T l₂ s₁ = some s₂) : runC T (l₁ ++ l₂) s = some s₂ := by
  induction l₁ generalizing s with
  | nil => simp only [runC, Option.some.injEq] at h₁; subst h₁; exact h₂
  | cons c l ih =>
    obtain ⟨σ, k⟩ := s
    simp only [runC] at h₁
    simp only [List.cons_append, runC]
    split at h₁
    · rename_i s' hs
      first
        | exact ih s' h₁
        | (rw [hs]; exact ih s' h₁)
    · simp at h₁

end LP1Proof.B1
