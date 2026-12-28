/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The L-P1 checked symbolic run `LP1Proof.B1.runC` with **hash-consing** (new, generic). `ck2` is `ck`
except for `.ac c₁ c₂ a`: if the L-P1 check (fresh atom `k`) fails, the AND may reuse the first
table atom `i = T.idxOf (.mul f₁ f₂)` with `i < k` (same pair of input forms), checked syntactically
as for a fresh atom (`a` is `[]`, `T[i]? = some (.mul f₁ f₂)`, every index of `f₁ ++ f₂` is `< i`).
`.au` is unchanged: it needs `a = [j]` with `T[j]? = some (.mul f₁ f₂)`. `runC2_sound`: same
conclusion as `runC_sound`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1FProof.Defs

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1FProof.HC

open LP1Spec LP1Proof LP1Proof.B1

/-- Reuse branch of an AND compute. -/
def reuseAt (T : List AD) (k : ℕ) (σ : List (List ℕ)) (c₁ c₂ a i : ℕ) : Option (List (List ℕ) × ℕ) :=
  if i < k ∧ c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a ∧ gs σ a = [] ∧
      T[i]? = some (.mul (gs σ c₁) (gs σ c₂)) ∧ (∀ j ∈ gs σ c₁ ++ gs σ c₂, j < i) then
    some (ss σ a [i], k)
  else none

/-- Reuse branch of an AND compute: the first table atom with the same input pair. -/
def reuse (T : List AD) (k : ℕ) (σ : List (List ℕ)) (c₁ c₂ a : ℕ) : Option (List (List ℕ) × ℕ) :=
  reuseAt T k σ c₁ c₂ a (T.idxOf (.mul (gs σ c₁) (gs σ c₂)))

/-- One checked symbolic step with hash-consing. -/
def ck2 (T : List AD) (k : ℕ) (σ : List (List ℕ)) : Cd → Option (List (List ℕ) × ℕ)
  | .ac c₁ c₂ a =>
      match ck T k σ (.ac c₁ c₂ a) with
      | some r => some r
      | none => reuse T k σ c₁ c₂ a
  | c => ck T k σ c

/-- Checked symbolic run with hash-consing. -/
def runC2 (T : List AD) : List Cd → List (List ℕ) × ℕ → Option (List (List ℕ) × ℕ)
  | [], s => some s
  | c :: cs, (σ, k) =>
      match ck2 T k σ c with
      | some s' => runC2 T cs s'
      | none => none

theorem reuse_sound (T : List AD) (β₀ : BitAssignment 108) (R : ℕ → BitAssignment 108 → ZMod 2)
    (c₁ c₂ a i : ℕ) (k k' : ℕ) (σ σ' : List (List ℕ)) (β : BitAssignment 108)
    (h : reuseAt T k σ c₁ c₂ a i = some (σ', k')) (hr : Rel T β₀ σ β) :
    (toPc (.ac c₁ c₂ a)).ok R cst β ∧ Rel T β₀ σ' ((toPc (.ac c₁ c₂ a)).map β) := by
  obtain ⟨hl, hv⟩ := hr
  unfold reuseAt at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have hc' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a :=
    ⟨h1, h2, h3, h4, h5, h6⟩
  rw [toPc, dif_pos hc']
  have hk : av T β₀ i = fev T β₀ (gs σ c₁) * fev T β₀ (gs σ c₂) := by
    rw [av_spec T β₀ i _ h8 (by simpa [AD.idx] using h9)]; rfl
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

theorem ck2_sound (T : List AD) (β₀ : BitAssignment 108) (R : ℕ → BitAssignment 108 → ZMod 2)
    (hR : ∀ v (β : BitAssignment 108), 81 ≤ v → v < 104 →
      (∀ w : Fin 108, w.val < 25 → β w = fev T β₀ [w.val]) → R v β = fev T β₀ [recW v])
    (c : Cd) (k k' : ℕ) (σ σ' : List (List ℕ)) (β : BitAssignment 108)
    (h : ck2 T k σ c = some (σ', k')) (hr : Rel T β₀ σ β) :
    (toPc c).ok R cst β ∧ Rel T β₀ σ' ((toPc c).map β) := by
  cases c with
  | ac c₁ c₂ a =>
    simp only [ck2] at h
    split at h
    · rename_i r hr'
      simp only [Option.some.injEq] at h
      subst h
      exact ck_sound T β₀ R hR _ k k' σ σ' β hr' hr
    · exact reuse_sound T β₀ R c₁ c₂ a _ k k' σ σ' β h hr
  | cx c t => exact ck_sound T β₀ R hR _ k k' σ σ' β h hr
  | x q => exact ck_sound T β₀ R hR _ k k' σ σ' β h hr
  | au c₁ c₂ a => exact ck_sound T β₀ R hR _ k k' σ σ' β h hr
  | hm v a => exact ck_sound T β₀ R hR _ k k' σ σ' β h hr

theorem runC2_sound (T : List AD) (β₀ : BitAssignment 108) (R : ℕ → BitAssignment 108 → ZMod 2)
    (hR : ∀ v (β : BitAssignment 108), 81 ≤ v → v < 104 →
      (∀ w : Fin 108, w.val < 25 → β w = fev T β₀ [w.val]) → R v β = fev T β₀ [recW v]) :
    ∀ (cs : List Cd) (k k' : ℕ) (σ σ' : List (List ℕ)) (β : BitAssignment 108),
      runC2 T cs (σ, k) = some (σ', k') → Rel T β₀ σ β →
      okL R cst (cs.map toPc) β ∧ Rel T β₀ σ' (runL (cs.map toPc) β)
  | [], k, k', σ, σ', β, h, hr => by
      simp only [runC2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, hr⟩
  | c :: cs, k, k', σ, σ', β, h, hr => by
      simp only [runC2] at h
      split at h
      · rename_i s' hs
        obtain ⟨σ₁, k₁⟩ := s'
        have h1 := ck2_sound T β₀ R hR c k k₁ σ σ₁ β hs hr
        have h2 := runC2_sound T β₀ R hR cs k₁ k' σ₁ σ' _ h h1.2
        exact ⟨⟨h1.1, h2.1⟩, h2.2⟩
      · simp at h

theorem runC2_append (T : List AD) (l₁ l₂ : List Cd) (s s₁ s₂ : List (List ℕ) × ℕ)
    (h₁ : runC2 T l₁ s = some s₁) (h₂ : runC2 T l₂ s₁ = some s₂) : runC2 T (l₁ ++ l₂) s = some s₂ := by
  induction l₁ generalizing s with
  | nil => simp only [runC2, Option.some.injEq] at h₁; subst h₁; exact h₂
  | cons c l ih =>
    obtain ⟨σ, k⟩ := s
    simp only [runC2] at h₁
    simp only [List.cons_append, runC2]
    split at h₁
    · rename_i s' hs
      first
        | exact ih s' h₁
        | (rw [hs]; exact ih s' h₁)
        | (simp only [hs]; exact ih s' h₁)
    · simp at h₁

end LP1FProof.HC
