/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

SOLUTION module: proofs of the two connecting theorems of `A5K.Statement`, under the SAME names
(`A5K.arcsin_correctness_k25`, `A5K.arcsin_k25_const_cost`). Does NOT import the statement module.

* `A4Spec.Corr.program_realizes`  (A4Proof.Corr) — A4Spec.program realizes `arcsinTableUnitary zC`
  as an exact clean subroutine on every disjoint placement.
* `A4Spec.Cost.program_spacetime` (A4Proof.Cost) — TOFF = 0 and `T count * 108 ≤ 491616`.
* `A2BTProof.zC_eq_z40Fin`         (A2BTProof.ZCTable) — on `arcsinValidInputs 25`, `zC = z40Fin`.
* `LP2Spec.M40.CG.accurate_all`    (LP2CGEN2.SolutionAll) — `AccurateOn 0 8388608` for `z40Fin`.

The witness table `z` is `A2BTSpec.zC`. Accuracy transfers `zC → z40Fin` then uses the model
accuracy; realization and cost are the A4 facts verbatim.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A4Proof.Corr
public import QuantumComputationSpecs.A5MSpec.M.A4Proof.Cost
public import QuantumComputationSpecs.A5MSpec.M.A2BTProof.ZCTable
public import QuantumComputationSpecs.A5MProof.M.LP2CGEN2.SolutionAll

@[expose] public section

open Operator QProg
open QuantumComputation.Specs

set_option linter.style.longLine false

namespace A5K

/-- **[main] correctness at `.k25`** (same statement as `A5K.Statement.arcsin_correctness_k25`). -/
theorem arcsin_correctness_k25 :
    ∃ z : Fin (2 ^ ArcsinPrec.k25.k) → Fin (2 ^ ArcsinPrec.k25.k),
      (∀ y ∈ arcsinValidInputs ArcsinPrec.k25.k,
          SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z y)) ∧
      ∀ {n : ℕ}
        (rData : QRegister (2 * ArcsinPrec.k25.k) n)
        (rAnc : QRegister 58 n)
        (hdisj : rData.DisjointWires rAnc),
        RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary z)
          (A4Spec.program rData rAnc).compile := by
  refine ⟨A2BTSpec.zC, ?_, ?_⟩
  · -- accuracy of `zC` on the valid inputs, via `zC = z40Fin` and the model accuracy
    intro y hy
    have hmem : |twosCompInt y| ≤ (2 : ℤ) ^ (ArcsinPrec.k25.k - 2) := by
      have h := hy
      simp only [arcsinValidInputs, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    have e : (2 : ℤ) ^ (ArcsinPrec.k25.k - 2) = 8388608 := by
      show (2 : ℤ) ^ (25 - 2) = 8388608
      norm_num
    rw [e] at hmem
    have hacc : SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (LP2Spec.M40.z40Fin y) :=
      LP2Spec.M40.CG.accurate_all y (abs_nonneg _) hmem
    have hz : A2BTSpec.zC y = LP2Spec.M40.z40Fin y := A2BTProof.zC_eq_z40Fin y hy
    rw [hz]
    exact hacc
  · -- realization on every disjoint placement is the A4 fact verbatim
    intro n rData rAnc hdisj
    exact A4Spec.Corr.program_realizes rData rAnc hdisj

/-- **[main] constant spacetime cost at `.k25`** (same statement as
`A5K.Statement.arcsin_k25_const_cost`). -/
theorem arcsin_k25_const_cost :
    ∀ {n : ℕ}
      (rData : QRegister (2 * ArcsinPrec.k25.k) n)
      (rAnc : QRegister 58 n),
      (A4Spec.program rData rAnc).count PrimitiveGate.TOFF = 0 ∧
        (A4Spec.program rData rAnc).count PrimitiveGate.T * (2 * ArcsinPrec.k25.k + 58) ≤ 491616 := by
  intro n rData rAnc
  exact A4Spec.Cost.program_spacetime rData rAnc

end A5K

#print axioms A5K.arcsin_correctness_k25
#print axioms A5K.arcsin_k25_const_cost
