/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Final assembly of B1 from (a), (c), (b) and `LP1Proof.chain`. `block_realizes'` is the statement of
`LP1Spec.BAddC0.block_realizes` written with the copies of `B1Debt.lean`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Close

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof.B1

open LP1Spec LP1Proof

/-- No code writes a `y` wire (wires `0..24`). -/
def cgood : Cd → Bool
  | .cx _ t => 25 ≤ t
  | .x q => 25 ≤ q
  | .ac _ _ a => 25 ≤ a
  | .au _ _ a => 25 ≤ a
  | .hm _ a => 25 ≤ a

theorem codes_good : ∀ c ∈ codes, cgood c = true := by decide +kernel
theorem codes_hmv_nodup : (codes.filterMap hmv).Nodup := by decide +kernel
theorem codes_hmv_range : ∀ v ∈ codes.filterMap hmv, 81 ≤ v ∧ v < 104 := by decide +kernel

theorem map_y (c : Cd) (hc : cgood c = true) (β : BitAssignment 108) (i : Fin 25) :
    (toPc c).map β (yW i) = β (yW i) := by
  have hi : (yW i).val = i.val := rfl
  have hne : ∀ (t : ℕ) (ht : t < 108), 25 ≤ t → yW i ≠ ⟨t, ht⟩ := by
    intro t ht h25 e
    have h1 : i.val = t := congrArg Fin.val e
    have h2 := i.isLt
    omega
  cases c with
  | cx c t =>
    simp only [cgood, decide_eq_true_eq] at hc
    by_cases h : c < 108 ∧ t < 108 ∧ c ≠ t
    · rw [toPc, dif_pos h]
      simp only [Pc.map]
      rw [cnotPerm_apply_of_ne (fun e ↦ h.2.2 (congrArg Fin.val e)),
        Function.update_of_ne (hne t h.2.1 hc)]
    · rw [toPc, dif_neg h]; rfl
  | x q =>
    simp only [cgood, decide_eq_true_eq] at hc
    by_cases h : q < 108
    · rw [toPc, dif_pos h]
      simp only [Pc.map, xPerm_apply]
      rw [Function.update_of_ne (hne q h hc)]
    · rw [toPc, dif_neg h]; rfl
  | ac c₁ c₂ a =>
    simp only [cgood, decide_eq_true_eq] at hc
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPc, dif_pos h]
      simp only [Pc.map]
      rw [toffPerm_apply_of_ne ⟨fun e ↦ h.2.2.2.1 (congrArg Fin.val e),
        fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e), fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e)⟩,
        Function.update_of_ne (hne a h.2.2.1 hc)]
    · rw [toPc, dif_neg h]; rfl
  | au c₁ c₂ a =>
    simp only [cgood, decide_eq_true_eq] at hc
    by_cases h : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPc, dif_pos h]
      simp only [Pc.map]
      rw [toffPerm_apply_of_ne ⟨fun e ↦ h.2.2.2.1 (congrArg Fin.val e),
        fun e ↦ h.2.2.2.2.1 (congrArg Fin.val e), fun e ↦ h.2.2.2.2.2 (congrArg Fin.val e)⟩,
        Function.update_of_ne (hne a h.2.2.1 hc)]
    · rw [toPc, dif_neg h]; rfl
  | hm v a =>
    simp only [cgood, decide_eq_true_eq] at hc
    by_cases h : a < 108
    · rw [toPc, dif_pos h]
      simp only [Pc.map]
      rw [Function.update_of_ne (hne a h hc)]
    · rw [toPc, dif_neg h]; rfl

theorem rec_congr (F : ℕ → ℕ) (v : ℕ) (β β' : BitAssignment 108)
    (h : ∀ i, β' (yW i) = β (yW i)) : rec F v β' = rec F v β := by
  have : regV yW β' = regV yW β := by
    unfold regV; exact Finset.sum_congr rfl fun i _ ↦ by rw [h]
  simp only [rec, this]

theorem toPc_hmr (c : Cd) (v : ℕ) (a : Wire 108) (h : toPc c = .hmr v a) : c = .hm v a.val := by
  cases c with
  | cx c t =>
    by_cases h' : c < 108 ∧ t < 108 ∧ c ≠ t
    · rw [toPc, dif_pos h'] at h; cases h
    · rw [toPc, dif_neg h'] at h; cases h
  | x q =>
    by_cases h' : q < 108
    · rw [toPc, dif_pos h'] at h; cases h
    · rw [toPc, dif_neg h'] at h; cases h
  | ac c₁ c₂ a =>
    by_cases h' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPc, dif_pos h'] at h; cases h
    · rw [toPc, dif_neg h'] at h; cases h
  | au c₁ c₂ a =>
    by_cases h' : c₁ < 108 ∧ c₂ < 108 ∧ a < 108 ∧ c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
    · rw [toPc, dif_pos h'] at h; cases h
    · rw [toPc, dif_neg h'] at h; cases h
  | hm v' a' =>
    by_cases h' : a' < 108
    · rw [toPc, dif_pos h'] at h; cases h; rfl
    · rw [toPc, dif_neg h'] at h; cases h

theorem hmv_of_hmr (c : Cd) (v : ℕ) (a : Wire 108) (h : toPc c = .hmr v a) : hmv c = some v := by
  rw [toPc_hmr c v a h]; simp [hmv, a.isLt]

theorem goodL_codes (F : ℕ → ℕ) : ∀ l : List Cd, (∀ c ∈ l, cgood c = true) →
    (l.filterMap hmv).Nodup → (∀ v ∈ l.filterMap hmv, 81 ≤ v ∧ v < 104) →
    GoodL (rec F) (l.map toPc)
  | [], _, _, _ => trivial
  | c :: l, hg, hn, hr => by
      have hgc := hg c List.mem_cons_self
      refine ⟨?_, ?_, goodL_codes F l (fun c' h ↦ hg c' (List.mem_cons_of_mem _ h)) ?_ ?_⟩
      · intro v a hva
        have hc := toPc_hmr c v a hva
        have hhv : hmv c = some v := hmv_of_hmr c v a hva
        rw [List.filterMap_cons, hhv] at hn hr
        refine ⟨by have := hr v List.mem_cons_self; omega, ?_, ?_⟩
        · intro a' hmem
          obtain ⟨c', hc', he⟩ := List.mem_map.mp hmem
          have := hmv_of_hmr c' v a' he
          exact (List.nodup_cons.mp hn).1 (List.mem_filterMap.mpr ⟨c', hc', this⟩)
        · intro w β x
          refine rec_congr F w β _ fun i ↦ ?_
          subst hc
          simp only [cgood, decide_eq_true_eq] at hgc
          rw [Function.update_of_ne]
          intro e; have := congrArg Fin.val e
          have hi : (yW i).val = i.val := rfl
          rw [hi] at this; omega
      · intro w β
        exact rec_congr F w β _ (map_y c hgc β)
      · rw [List.filterMap_cons] at hn
        split at hn
        · exact hn
        · exact (List.nodup_cons.mp hn).2
      · intro v hv
        apply hr
        rw [List.filterMap_cons]
        split
        · exact hv
        · exact List.mem_cons_of_mem _ hv

theorem realizesWithDebt_congr_map {n : ℕ} {P : DynamicCircuit ℕ n} {S : BitAssignment n → Prop}
    {g g' : BitAssignment n → BitAssignment n} {W : ℕ → Prop} {φin φout : Debt ℕ n}
    (h : RealizesWithDebt P S g W φin φout) (he : ∀ β, S β → g β = g' β) :
    RealizesWithDebt P S g' W φin φout := by
  classical
  have hB : basisMap S g = basisMap S g' := by
    funext i j
    unfold basisMap
    by_cases hs : S (basisBits n j)
    · rw [he _ hs]
    · simp [hs]
  have hI : imageOn S g = imageOn S g' := by
    funext γ
    apply propext
    constructor
    · rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, (he β hβ).symm⟩
    · rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, he β hβ⟩
  intro Θ hΘ hs σ
  rw [← hB]
  exact h Θ hΘ (hI ▸ hs) σ

/-- **B1 (copy-definition form).** -/
theorem block_realizes' (F : ℕ → ℕ) :
    RealizesWithDebt (translate LP1Spec.BAddC0.block : DynamicCircuit ℕ 108) (valid F) g wr
      noDebt (debt F) := by
  have hW : ∀ v a, Pc.hmr v a ∈ ps → wr v := by
    intro v a hmem
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hmem
    exact Or.inr (codes_hmv_range v (List.mem_filterMap.mpr ⟨c, hc, hmv_of_hmr c v a he⟩))
  have hc := chain (rec F) cst wr (Or.inl rfl) ps (valid F) noDebt
    (goodL_codes F codes codes_good codes_hmv_nodup codes_hmv_range) hW
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun β hβ ↦ (run_valid F β hβ).1)
  have h1 := realizesWithDebt_congr_out hc.1 (φout' := debt F) (fun σ γ _ ↦ by
    rw [← ndL_eq_debt F σ γ]; simp [noDebt])
  have h2 := realizesWithDebt_congr_map h1 (fun β hβ ↦ runL_eq_g F β hβ)
  exact realizesWithDebt_of_wp_eq wp_block_eq h2

end LP1Proof.B1
