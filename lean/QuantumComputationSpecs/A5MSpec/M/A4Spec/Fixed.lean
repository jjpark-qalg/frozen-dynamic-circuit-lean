/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Agreement of the placement with the fixed placement of `A2BTSpec`.

These are confirmation theorems, not main theorems.

* `place_y`, `place_b`, `place_anc` — the correspondence table of the placement, for every `n`,
  `rData`, `rAnc`: bit `i` of `y` (kmx wire `i`) goes to position `25 + i` of `rData`, bit `i` of
  `b` (kmx wire `25 + i`) to position `i` of `rData`, work wire `j` (kmx wire `50 + j`) to position
  `j` of `rAnc`.
* `place_rData`, `place_rAnc` — the placement sends the fixed registers
  (`A2BTSpec.rData`, `A2BTSpec.rAnc`) position by position onto the given registers. So the
  fixed placement and the placement of `A4Spec` are the same correspondence.
* `place_range` — every placed wire is a wire of `rData` or of `rAnc` (no wire outside the two
  registers is ever named by the placed program).
* `place_injective` — with `hdisj` the placement is injective (`G3Lift.placeFun_injective`).
* `placeFun_fixed`, `program_fixed` — **2.3**: at `n = N = 108` with the fixed-placement registers
  the placement is the identity and  `A4Spec.program` is `G2CPS.tree Arcsin.Var.v (translateG (n :=
  N) body)`. Proved from the definitions (the body is never unfolded).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A4Spec.Defs
public import QuantumComputationSpecs.A5MSpec.M.G3Lift.Solution

@[expose] public section

set_option linter.style.longLine false

namespace A4Spec

open G5P1Spec (N translateG)
open G5P2Spec (body)
open QuantumComputation.Specs
open G3Lift (placeFun mapWires)

/-! ## The correspondence table, for every placement -/

section Place
variable {n : ℕ} (rD : QRegister 50 n) (rA : QRegister 58 n)

/-- bit `i` of `y` (kmx wire `q_i`) ↦ position `25 + i` of `rData` (the high 25 positions). -/
theorem place_y (i : Fin 25) :
    placeFun rD rA ⟨i.val, by omega⟩ = rD ⟨25 + i.val, by omega⟩ := by
  have hi := i.isLt
  unfold placeFun
  rw [dif_pos (show i.val < 25 from hi)]

/-- bit `i` of `b` (kmx wire `q_{25+i}`) ↦ position `i` of `rData` (the low 25 positions). -/
theorem place_b (i : Fin 25) :
    placeFun rD rA ⟨25 + i.val, by omega⟩ = rD ⟨i.val, by omega⟩ := by
  have hi := i.isLt
  unfold placeFun
  rw [dif_neg (show ¬ 25 + i.val < 25 by omega), dif_pos (show 25 + i.val < 50 by omega)]
  exact congrArg (fun j ↦ rD j) (Fin.ext (by simp only; omega))

/-- work wire `j` (kmx wire `q_{50+j}`) ↦ position `j` of `rAnc`. -/
theorem place_anc (j : Fin 58) :
    placeFun rD rA ⟨50 + j.val, by omega⟩ = rA j := by
  have hj := j.isLt
  unfold placeFun
  rw [dif_neg (show ¬ 50 + j.val < 25 by omega), dif_neg (show ¬ 50 + j.val < 50 by omega)]
  exact congrArg (fun k ↦ rA k) (Fin.ext (by simp only; omega))

/-- the placement sends the fixed-placement fixed target register onto `rData`, position by position. -/
theorem place_rData (i : Fin 50) : placeFun rD rA (A2BTSpec.rData i) = rD i := by
  have e := A2BTSpec.rData_val i
  have hi := i.isLt
  unfold placeFun
  split_ifs with h1 h2 <;> first
    | exact congrArg (fun j ↦ rD j) (Fin.ext (by simp only; split_ifs at e <;> omega))
    | (exfalso; split_ifs at e <;> omega)

/-- the placement sends the fixed-placement fixed workspace register onto `rAnc`, position by position. -/
theorem place_rAnc (j : Fin 58) : placeFun rD rA (A2BTSpec.rAnc j) = rA j := by
  have e := A2BTSpec.rAnc_val j
  unfold placeFun
  split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · exact congrArg (fun k ↦ rA k) (Fin.ext (by simp only; omega))

/-- every placed wire is a wire of `rData` or a wire of `rAnc`. -/
theorem place_range (q : Fin 108) :
    (∃ i, rD i = placeFun rD rA q) ∨ (∃ j, rA j = placeFun rD rA q) := by
  unfold placeFun
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- with disjoint registers the placement is injective (`G3Lift.placeFun_injective`). -/
theorem place_injective (hdisj : rD.DisjointWires rA) : Function.Injective (placeFun rD rA) :=
  G3Lift.placeFun_injective rD rA hdisj

end Place

/-! ## 2.3 — the fixed placement of fixed-placement -/

/-- at the fixed-placement fixed placement the placement function is the identity of the 108 wires. -/
theorem placeFun_fixed : placeFun A2BTSpec.rData A2BTSpec.rAnc = id := by
  funext q
  apply Fin.ext
  have hq := q.isLt
  unfold placeFun
  split_ifs with h1 h2
  · rw [A2BTSpec.rData_val]
    simp only [id]
    split_ifs <;> omega
  · rw [A2BTSpec.rData_val]
    simp only [id]
    split_ifs <;> omega
  · rw [A2BTSpec.rAnc_val]
    simp only [id]
    omega

/-- **2.3 (fixed-placement agreement).**  At `n = N` with the fixed-placement registers,  `A4Spec.program` is the single-variable tree of the store program `translateG body`. -/
theorem program_fixed :
    program A2BTSpec.rData A2BTSpec.rAnc =
      G2CPS.tree Arcsin.Var.v (translateG (n := N) body) := by
  unfold program
  rw [placeFun_fixed, G3Lift.mapWires_id]

end A4Spec
