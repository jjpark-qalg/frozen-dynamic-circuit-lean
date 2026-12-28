/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of F4 (`Outer.g` injective) for the copied definitions `LP1FProof.D`. The block writes `T ← (T
+ a) mod 2^28` where `a = addend` reads only form wires outside `T`. Reuses the generic
lemma `LP1EProof.RegW.step_inj` (imported unchanged).
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1FProof.Defs

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1FProof.OuterI

open LP1Spec LP1Proof LP1ESpec LP1EProof LP1EProof.RegW LP1FSpec.Outer LP1FProof.D

theorem tW_inj : Function.Injective tW := by
  intro i j h; revert i j h; decide +kernel

/-- Form wires are outside the target register. -/
def formsOff : Bool :=
  cols.all fun c ↦ c.2.all fun f ↦ f.1.all fun q ↦
    (List.finRange 28).all fun i ↦ decide (tW i ≠ wq q)

theorem formsOff_true : formsOff = true := by decide +kernel

theorem formBit_congr (β β' : BitAssignment N) (f : List ℕ × Bool)
    (h : ∀ q ∈ f.1, β (wq q) = β' (wq q)) : formBit β f = formBit β' f := by
  unfold formBit
  rw [List.map_congr_left h]

theorem colsum_congr (β β' : BitAssignment N) (cs : List (ℕ × List (List ℕ × Bool)))
    (h : ∀ c ∈ cs, ∀ f ∈ c.2, ∀ q ∈ f.1, β (wq q) = β' (wq q)) :
    (cs.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum).sum =
      (cs.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β' f).val).sum).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')]
    have : (c.2.map fun f ↦ (formBit β f).val) = (c.2.map fun f ↦ (formBit β' f).val) :=
      List.map_congr_left fun f hf ↦ congrArg ZMod.val (formBit_congr β β' f (h c List.mem_cons_self f hf))
    rw [this]

theorem addend_congr (β β' : BitAssignment N)
    (h : ∀ c ∈ cols, ∀ f ∈ c.2, ∀ q ∈ f.1, β (wq q) = β' (wq q)) : addend β = addend β' := by
  unfold addend colSum
  rw [colsum_congr β β' cols h]

theorem g_injective' : Function.Injective D.g := by
  intro β β' e
  refine step_inj tW tW_inj addend (fun β β' hoff ↦ ?_) β β' e
  have hall := formsOff_true
  unfold formsOff at hall
  simp only [List.all_eq_true, decide_eq_true_eq] at hall
  exact addend_congr β β' fun c hc f hf q hq ↦
    hoff _ fun i ↦ hall c hc f hf q hq i (List.mem_finRange i)

end LP1FProof.OuterI
