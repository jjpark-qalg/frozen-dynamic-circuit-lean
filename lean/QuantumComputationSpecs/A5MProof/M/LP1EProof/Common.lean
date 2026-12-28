/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Generic lemmas for blocks without deferred measurement (m = 0), on top of the L-P1 chain theorem
`LP1Proof.chain` and the code lists `LP1Proof.B1.Cd` / `toPc` (reused unchanged). A code list
without `.hm` codes whose classical run passes the `okL` check on the valid inputs and computes `g`
there is a clean realization (`RealizesCleanOn`) of `g` writing only `b0`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1EProof.Defs

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1EProof

open LP1Spec LP1Proof LP1Proof.B1

variable {n : ℕ}

theorem runL_append (l₁ l₂ : List (Pc n)) (β : BitAssignment n) :
    runL (l₁ ++ l₂) β = runL l₂ (runL l₁ β) := by
  induction l₁ generalizing β with
  | nil => rfl
  | cons p l ih => exact ih (p.map β)

theorem okL_append (R : ℕ → BitAssignment n → ZMod 2) (C : ℕ → ZMod 2) (l₁ l₂ : List (Pc n))
    (β : BitAssignment n) :
    okL R C (l₁ ++ l₂) β ↔ okL R C l₁ β ∧ okL R C l₂ (runL l₁ β) := by
  induction l₁ generalizing β with
  | nil => simp [okL, runL]
  | cons p l ih =>
    show (p.ok R C β ∧ okL R C (l ++ l₂) (p.map β)) ↔
      (p.ok R C β ∧ okL R C l (p.map β)) ∧ okL R C l₂ (runL l (p.map β))
    rw [ih]; tauto

/-- No deferred-measurement piece. -/
def NoHm (l : List (Pc n)) : Prop := ∀ p ∈ l, ∀ v a, p ≠ .hmr v a

theorem goodL_of_noHm : ∀ (l : List (Pc n)), NoHm l → GoodL (fun _ _ ↦ (0 : ZMod 2)) l
  | [], _ => trivial
  | p :: ps, h => by
    refine ⟨fun v a hp ↦ absurd hp (h p List.mem_cons_self v a), fun _ _ ↦ rfl, ?_⟩
    exact goodL_of_noHm ps fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem ndL_of_noHm (R : ℕ → BitAssignment n → ZMod 2) (C : ℕ → ZMod 2) :
    ∀ (l : List (Pc n)), NoHm l → ∀ σ γ, ndL R C l σ γ = 0
  | [], _, _, _ => rfl
  | p :: ps, h, σ, γ => by
    have ih := ndL_of_noHm R C ps (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) σ γ
    show p.debt R C σ γ + ndL R C ps σ γ = 0
    rw [ih, add_zero]
    have hp := h p List.mem_cons_self
    cases p with
    | hmr v a => exact absurd rfl (hp v a)
    | _ => rfl

/-- A code is not a deferred HMR. -/
def notHm : Cd → Bool
  | .hm _ _ => false
  | _ => true

theorem toPc_ne_hmr (c : Cd) (hc : notHm c = true) (v : ℕ) (a : Wire 108) : toPc c ≠ .hmr v a := by
  cases c with
  | hm => simp [notHm] at hc
  | cx c t => simp only [toPc]; split_ifs <;> intro h <;> cases h
  | x q => simp only [toPc]; split_ifs <;> intro h <;> cases h
  | ac c₁ c₂ a => simp only [toPc]; split_ifs <;> intro h <;> cases h
  | au c₁ c₂ a => simp only [toPc]; split_ifs <;> intro h <;> cases h

theorem noHm_codes (cs : List Cd) (h : cs.all notHm = true) : NoHm (cs.map toPc) := by
  intro p hp v a
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact toPc_ne_hmr c (List.all_eq_true.mp h c hc) v a

/-- **Clean realization of an m = 0 code list.** -/
theorem clean_of_codes (cs : List Cd) (hcs : cs.all notHm = true) (P : DynamicCircuit ℕ 108)
    (hP : wp P.compile = wp (seqL (cs.map toPc)).compile)
    (S : BitAssignment 108 → Prop) (g : BitAssignment 108 → BitAssignment 108)
    (hrun : ∀ β, S β → okL (fun _ _ ↦ 0) (fun _ ↦ 0) (cs.map toPc) β ∧ runL (cs.map toPc) β = g β) :
    RealizesCleanOn P S g (fun v ↦ v = 0) := by
  have hN := noHm_codes cs hcs
  have hc := chain (fun _ _ ↦ (0 : ZMod 2)) (fun _ ↦ 0) (fun v ↦ v = 0) rfl (cs.map toPc) S noDebt
    (goodL_of_noHm _ hN) (fun v a hm ↦ absurd rfl (hN _ hm v a))
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun β hβ ↦ (hrun β hβ).1)
  have h1 := realizesWithDebt_congr_out hc.1 (φout' := noDebt) (fun σ γ _ ↦ by
    rw [ndL_of_noHm _ _ _ hN σ γ]; simp [noDebt])
  have h2 := realizesWithDebt_congr_map h1 (fun β hβ ↦ (hrun β hβ).2)
  exact realizesWithDebt_of_wp_eq hP h2

/-- `wp` of a translated block given as `seqT` of pieces. -/
theorem wp_of_translate {l : List KInstr} {cs : List Cd}
    (h : (translate l : DynamicCircuit ℕ 108) = seqT (cs.map toPc)) :
    wp (translate l : DynamicCircuit ℕ 108).compile = wp (seqL (cs.map toPc)).compile := by
  rw [h, wp_seqT_eq]

end LP1EProof
