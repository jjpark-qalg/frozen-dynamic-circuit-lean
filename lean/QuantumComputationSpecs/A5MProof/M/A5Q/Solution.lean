/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

SOLUTION module: proofs of the three theorems of `A5Q.Statement` under the SAME names
(`A5Q.arcsin_correctness_general`, `A5Q.arcsin_correctness`, `A5Q.arcsin_k25_const_cost`). Does NOT
import the statement module.

* `G1Disp.twosCompInt_roundTable` (`G1Disp.SolutionRound`): the rounding table decodes to the
  rounded value. `roundTable_accurate` below is the proof of the `G1Disp.arcsin_round_table` re-run
  with the explicit witness `roundTable k` (the theorem only states `∃ z`).
* `A5K.arcsin_correctness_k25`, `A5K.arcsin_k25_const_cost` (`A5K.Solution`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A5Q.Defs
public import QuantumComputationSpecs.A5MProof.M.A5K.Solution

@[expose] public section

open Operator QProg
open QuantumComputation.Specs

set_option linter.style.longLine false

namespace A5Q

/-! ## The rounding table is accurate (explicit witness) -/

/-- The rounding table `G1Disp.roundTable k` meets `SatisfiesArcsinAbsError ε` on every valid input
when `3 ≤ k` and `1 / 2^(k-1) ≤ ε`.  (Proof of the `G1Disp.arcsin_round_table`, with the
witness made explicit.) -/
theorem roundTable_accurate (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 1 / (2 : ℝ) ^ (k - 1) ≤ ε) :
    ∀ y ∈ arcsinValidInputs k, SatisfiesArcsinAbsError ε y (G1Disp.roundTable k y) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  intro y _
  unfold SatisfiesArcsinAbsError
  refine le_trans ?_ hε
  rw [twosCompFixed, G1Disp.twosCompInt_roundTable]
  set a := Real.arcsin (twosCompFixed y)
  have hs : (0 : ℝ) < (2 : ℝ) ^ (j + 3 - 2) := by positivity
  have hr := abs_sub_round (a * (2 : ℝ) ^ (j + 3 - 2))
  have hm : (G1Disp.roundTableInt (j + 3) y : ℝ) = (round (a * (2 : ℝ) ^ (j + 3 - 2)) : ℝ) := rfl
  have heq : (G1Disp.roundTableInt (j + 3) y : ℝ) / (2 : ℝ) ^ (j + 3 - 2) - a =
      -((a * (2 : ℝ) ^ (j + 3 - 2) - round (a * (2 : ℝ) ^ (j + 3 - 2))) /
        (2 : ℝ) ^ (j + 3 - 2)) := by
    rw [hm]; field_simp; ring
  rw [heq, abs_neg, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h2 : (2 : ℝ) ^ (j + 3 - 1) = 2 * (2 : ℝ) ^ (j + 3 - 2) := by
    rw [show j + 3 - 1 = (j + 3 - 2) + 1 by omega, pow_succ]; ring
  rw [h2]
  calc |a * (2 : ℝ) ^ (j + 3 - 2) - round (a * (2 : ℝ) ^ (j + 3 - 2))| ≤ 1 / 2 := hr
    _ = 1 / (2 * (2 : ℝ) ^ (j + 3 - 2)) * (2 : ℝ) ^ (j + 3 - 2) := by field_simp

/-! ## (a) the general branch -/

/-- **(a) general branch** (same statement as `A5Q.Statement.arcsin_correctness_general`). -/
theorem arcsin_correctness_general (p : ArcsinPrec)
    (hk : 3 ≤ p.k) (hε : 1 / (2 : ℝ) ^ (p.k - 1) ≤ p.eps) :
    ∃ z : Fin (2 ^ p.k) → Fin (2 ^ p.k),
      (∀ y ∈ arcsinValidInputs p.k, SatisfiesArcsinAbsError p.eps y (z y)) ∧
      ∀ {n : ℕ}
        (rData : QRegister (2 * p.k) n)
        (rAnc : QRegister (generalAncillas p) n)
        (hdisj : rData.DisjointWires rAnc),
        RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary z)
          (generalProgram p rData rAnc).compile := by
  refine ⟨G1Disp.roundTable p.k, roundTable_accurate p.k hk p.eps hε, ?_⟩
  intro n rData rAnc hdisj
  exact Lk.table_realizes Arcsin.Var.v (by omega) (G1Disp.roundTable p.k) rData rAnc hdisj

/-! ## Register re-indexing helpers -/

theorem castReg_rfl {m n : ℕ} (r : QRegister m n) : castReg (rfl : m = m) r = r := rfl

/-- Realization transfers along the ancilla re-indexing `castReg` (`m = m'`). -/
theorem realizes_castReg {Var : Type} [DecidableEq Var] {n k m m' : ℕ}
    (rT : QRegister k n) (hm : m = m') (rAnc : QRegister m n) (hdisj : rT.DisjointWires rAnc)
    (U : Unitary (2 ^ k)) (F : QRegister m' n → QProg Var (2 ^ n))
    (H : ∀ (rAnc' : QRegister m' n) (hd : rT.DisjointWires rAnc'),
      RealizesCleanSubroutine rT rAnc' hd U (F rAnc')) :
    RealizesCleanSubroutine rT rAnc hdisj U (F (castReg hm rAnc)) := by
  subst hm
  exact H rAnc hdisj

/-! ## (b) the combined theorems -/

/-- **(b1) correctness** (same statement as `A5Q.Statement.arcsin_correctness`). -/
theorem arcsin_correctness (p : ArcsinPrec)
    (hk : 3 ≤ p.k) (hε : 1 / (2 : ℝ) ^ (p.k - 1) ≤ p.eps) :
    ∃ z : Fin (2 ^ p.k) → Fin (2 ^ p.k),
      (∀ y ∈ arcsinValidInputs p.k, SatisfiesArcsinAbsError p.eps y (z y)) ∧
      ∀ {n : ℕ}
        (rData : QRegister (2 * p.k) n)
        (rAnc : QRegister (arcsinAncillas p) n)
        (hdisj : rData.DisjointWires rAnc),
        RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary z)
          (arcsinProgram p rData rAnc).compile := by
  by_cases h : p.k = 25 ∧ 1.25e-7 ≤ p.eps
  · -- `k = 25` branch: the circuit program and the A5K theorem
    obtain ⟨k, eps⟩ := p
    obtain ⟨hk25, heps⟩ := h
    change k = 25 at hk25
    change (1.25e-7 : ℝ) ≤ eps at heps
    subst hk25
    obtain ⟨z, hacc, hreal⟩ := A5K.arcsin_correctness_k25
    refine ⟨z, fun y hy ↦ ?_, ?_⟩
    · have h1 : SatisfiesArcsinAbsError ArcsinPrec.k25.eps y (z y) := hacc y hy
      unfold SatisfiesArcsinAbsError at h1 ⊢
      exact h1.trans heps
    · intro n rData rAnc hdisj
      have hc : (⟨25, eps⟩ : ArcsinPrec).k = 25 ∧ 1.25e-7 ≤ (⟨25, eps⟩ : ArcsinPrec).eps :=
        ⟨rfl, heps⟩
      have hA : arcsinAncillas ⟨25, eps⟩ = 58 := by unfold arcsinAncillas; exact if_pos hc
      have hprog : arcsinProgram ⟨25, eps⟩ rData rAnc =
          A4Spec.program rData (castReg hA rAnc) := by
        unfold arcsinProgram
        rw [dif_pos hc]
        rfl
      rw [hprog]
      exact realizes_castReg rData hA rAnc hdisj (arcsinTableUnitary z)
        (fun r ↦ (A4Spec.program rData r).compile) (fun r hd ↦ hreal rData r hd)
  · -- general branch
    obtain ⟨z, hacc, hreal⟩ := arcsin_correctness_general p hk hε
    refine ⟨z, hacc, ?_⟩
    intro n rData rAnc hdisj
    have hA : arcsinAncillas p = generalAncillas p := by unfold arcsinAncillas; exact if_neg h
    have hprog : arcsinProgram p rData rAnc = generalProgram p rData (castReg hA rAnc) := by
      unfold arcsinProgram
      rw [dif_neg h]
    rw [hprog]
    exact realizes_castReg rData hA rAnc hdisj (arcsinTableUnitary z)
      (fun r ↦ (generalProgram p rData r).compile) (fun r hd ↦ hreal rData r hd)

/-- **(b2) cost** (same statement as `A5Q.Statement.arcsin_k25_const_cost`). -/
theorem arcsin_k25_const_cost :
    SatisfiesArcsinSpacetimeBound .k25 arcsinK25ConstCost := by
  intro n rData rAnc
  have hc : ArcsinPrec.k25.k = 25 ∧ 1.25e-7 ≤ ArcsinPrec.k25.eps := ⟨rfl, le_rfl⟩
  have hA : arcsinAncillas .k25 = 58 := by unfold arcsinAncillas; exact if_pos hc
  have hprog : arcsinProgram .k25 rData rAnc = A4Spec.program rData (castReg hA rAnc) := by
    unfold arcsinProgram
    rw [dif_pos hc]
    rfl
  obtain ⟨h1, h2⟩ := A5K.arcsin_k25_const_cost rData (castReg hA rAnc)
  have hq : 2 * ArcsinPrec.k25.k + arcsinAncillas .k25 = 2 * ArcsinPrec.k25.k + 58 := by rw [hA]
  refine ⟨?_, ?_⟩
  · rw [hprog]; exact h1
  · show (arcsinProgram .k25 rData rAnc).count PrimitiveGate.T *
        (2 * ArcsinPrec.k25.k + arcsinAncillas .k25) ≤ 491616
    rw [hq, hprog]
    exact h2

end A5Q

#print axioms A5Q.roundTable_accurate
#print axioms A5Q.arcsin_correctness_general
#print axioms A5Q.arcsin_correctness
#print axioms A5Q.arcsin_k25_const_cost
