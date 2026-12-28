/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of E8 (`Horner.g` injective) for the copied definitions `LP1EProof.D.Horner`. A pass writes
`lo ← (lo + a) mod 2^12` where `a` reads only wires outside `lo`; the decrement writes `hi ← (hi +
(64 - lo[11])) mod 2^6` where `lo[11]` is outside `hi`. Generic lemma `step_inj`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1EProof.BarrelProof

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1EProof.RegW

open LP1Spec LP1Proof

variable {n : ℕ}

theorem bits_inj (k : ℕ) (b b' : Fin k → ZMod 2)
    (h : ∑ i : Fin k, (b i).val * 2 ^ (i : ℕ) = ∑ i : Fin k, (b' i).val * 2 ^ (i : ℕ)) : b = b' := by
  funext i
  have := congrArg (fun x ↦ Nat.testBit x i) h
  simp only [sum_testBit, dif_pos i.isLt] at this
  rcases bit_cases (b i) with h1 | h1 <;> rcases bit_cases (b' i) with h2 | h2 <;>
    simp_all

theorem regWrite_off {k : ℕ} (ws : Fin k → Wire n) (v : ℕ) (β : BitAssignment n) (w : Wire n)
    (h : ∀ i, ws i ≠ w) : regWrite ws v β w = β w := by
  unfold regWrite
  rw [List.find?_eq_none.mpr (fun i _ ↦ by simpa using h i)]

theorem regWrite_on {k : ℕ} (ws : Fin k → Wire n) (hws : Function.Injective ws) (v : ℕ)
    (β : BitAssignment n) (i : Fin k) : regWrite ws v β (ws i) = if v.testBit i then 1 else 0 := by
  unfold regWrite
  rcases hc : (List.finRange k).find? (fun j ↦ decide (ws j = ws i)) with _ | j
  · exfalso
    have := List.find?_eq_none.mp hc i (List.mem_finRange i)
    simp at this
  · have e : ws j = ws i := by simpa using List.find?_some hc
    rw [hws e]

theorem regVal_regWrite {k : ℕ} (ws : Fin k → Wire n) (hws : Function.Injective ws) (v : ℕ)
    (β : BitAssignment n) : regVal ws (regWrite ws v β) = v % 2 ^ k := by
  unfold regVal
  simp only [regWrite_on ws hws]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [sum_testBit, Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · rw [dif_pos hj]
    simp only [hj, decide_true, Bool.true_and]
    cases v.testBit j <;> decide
  · rw [dif_neg hj]; simp [hj]

theorem regVal_lt {k : ℕ} (ws : Fin k → Wire n) (β : BitAssignment n) : regVal ws β < 2 ^ k :=
  sum_lt k (fun i ↦ β (ws i))

/-- A register write `r ← (r + a) mod 2^k`, with `a` reading only wires outside `r`, is injective. -/
theorem step_inj {k : ℕ} (ws : Fin k → Wire n) (hws : Function.Injective ws)
    (a : BitAssignment n → ℕ)
    (ha : ∀ β β', (∀ w, (∀ i, ws i ≠ w) → β w = β' w) → a β = a β') (β β' : BitAssignment n)
    (h : regWrite ws ((regVal ws β + a β) % 2 ^ k) β =
      regWrite ws ((regVal ws β' + a β') % 2 ^ k) β') : β = β' := by
  have off : ∀ w, (∀ i, ws i ≠ w) → β w = β' w := by
    intro w hw
    have := congrFun h w
    rwa [regWrite_off ws _ _ w hw, regWrite_off ws _ _ w hw] at this
  have haa := ha β β' off
  have hv := congrArg (regVal ws) h
  rw [regVal_regWrite ws hws, regVal_regWrite ws hws, Nat.mod_mod, Nat.mod_mod, haa] at hv
  have hx : regVal ws β = regVal ws β' := by
    have hm : regVal ws β ≡ regVal ws β' [MOD 2 ^ k] := Nat.ModEq.add_right_cancel' (a β') hv
    rw [Nat.ModEq, Nat.mod_eq_of_lt (regVal_lt ws β), Nat.mod_eq_of_lt (regVal_lt ws β')] at hm
    exact hm
  have hb := bits_inj k (fun i ↦ β (ws i)) (fun i ↦ β' (ws i)) hx
  funext w
  by_cases hw : ∃ i, ws i = w
  · obtain ⟨i, rfl⟩ := hw
    exact congrFun hb i
  · exact off w fun i e ↦ hw ⟨i, e⟩

end LP1EProof.RegW

namespace LP1EProof.HornerI

open LP1Spec LP1Proof LP1EProof LP1EProof.RegW LP1EProof.D LP1EProof.D.Horner LP1ESpec.Horner

theorem loW_inj : Function.Injective loW := by
  intro i j h; revert i j h; decide +kernel

theorem hiW_inj : Function.Injective hiW := by
  intro i j h; revert i j h; decide +kernel

/-- Form wires are outside `lo`. -/
def formsOff : Bool :=
  passes.all fun p ↦ (p.1.all fun c ↦ c.2.all fun f ↦ f.1.all fun q ↦
      (List.finRange 12).all fun i ↦ decide (loW i ≠ wq q)) &&
    (p.2.all fun f ↦ f.1.all fun q ↦ (List.finRange 12).all fun i ↦ decide (loW i ≠ wq q))

theorem formsOff_true : formsOff = true := by decide +kernel

theorem formBit_congr (β β' : BitAssignment N) (f : List ℕ × Bool)
    (h : ∀ q ∈ f.1, β (wq q) = β' (wq q)) : formBit β f = formBit β' f := by
  unfold formBit
  rw [List.map_congr_left h]

theorem passAdd_congr (β β' : BitAssignment N)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool))
    (h : ∀ f, ((∃ c ∈ p.1, f ∈ c.2) ∨ f ∈ p.2) → ∀ q ∈ f.1, β (wq q) = β' (wq q)) :
    passAdd β p = passAdd β' p := by
  unfold passAdd
  congr 1
  · congr 1
    refine List.map_congr_left fun c hc ↦ ?_
    congr 2
    exact List.map_congr_left fun f hf ↦ by
      rw [formBit_congr β β' f (h f (Or.inl ⟨c, hc, hf⟩))]
  · congr 2
    exact List.map_congr_left fun f hf ↦ by rw [formBit_congr β β' f (h f (Or.inr hf))]

theorem passStep_inj (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool))
    (hp : p ∈ passes) : Function.Injective fun β ↦ passStep β p := by
  intro β β' e
  refine step_inj loW loW_inj (fun β ↦ passAdd β p) (fun β β' hoff ↦ ?_) β β' e
  have hall := formsOff_true
  unfold formsOff at hall
  have hp' := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp'
  refine passAdd_congr β β' p fun f hf q hq ↦ hoff _ fun i ↦ ?_
  rcases hf with ⟨c, hc, hfc⟩ | hf
  · exact hp'.1 c hc f hfc q hq i (List.mem_finRange i)
  · exact hp'.2 f hf q hq i (List.mem_finRange i)

theorem lo11_off : ∀ i, hiW i ≠ loW 11 := by decide +kernel

theorem dec_inj : Function.Injective fun γ : BitAssignment N ↦
    regWrite hiW ((regVal hiW γ + 2 ^ 6 - (γ (loW 11)).val) % 2 ^ 6) γ := by
  intro β β' e
  have hle : ∀ γ : BitAssignment N, (γ (loW 11)).val ≤ 2 ^ 6 := fun γ ↦
    le_trans (Nat.le_of_lt (ZMod.val_lt _)) (by norm_num)
  simp only [Nat.add_sub_assoc (hle _)] at e
  exact step_inj hiW hiW_inj (fun γ ↦ 2 ^ 6 - (γ (loW 11)).val)
    (fun β β' hoff ↦ by simp only [hoff _ lo11_off]) β β' e

theorem g_injective' : Function.Injective D.Horner.g := by
  have hp : Function.Injective fun β ↦ passes.foldl passStep β :=
    LP1EProof.BarrelP.foldl_inj passStep passes passStep_inj
  intro β β' e
  exact hp (dec_inj e)

end LP1EProof.HornerI
