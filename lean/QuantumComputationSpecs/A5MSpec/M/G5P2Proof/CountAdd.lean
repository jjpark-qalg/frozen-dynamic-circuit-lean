/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Additivity of the gate count of `translateG` over a boundary whose right-hand list does not start
with a `CCX` or a `CZ … if` (the only second halves of the two L-P1 pairs), so no pair can straddle
the boundary whatever the left-hand list ends with.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.GKmb
public import QuantumComputation.Circuits.ResourceCounting

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec

variable {n : ℕ}

/-- The instruction cannot be the second half of an L-P1 pair. -/
def notSecond : GInstr → Bool
  | .base (.ccx _ _ _) => false
  | .base (.czIf _ _ _) => false
  | _ => true

/-- The list does not start with a possible second half of an L-P1 pair. -/
def headSafe : List GInstr → Bool
  | [] => true
  | j :: _ => notSecond j

theorem pairHead?_none (i : GInstr) {j : GInstr} (h : notSecond j = true) :
    pairHead? (n := n) i j = none := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
    rcases j with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
    first | rfl | (simp [notSecond] at h)

theorem count_from_append {a : ℕ} (g : PrimitiveGate a) (y : List GInstr)
    (hy : headSafe y = true) :
    ∀ (m : ℕ) (i : GInstr) (x : List GInstr), x.length ≤ m →
      (translateGFrom (n := n) i (x ++ y)).count g =
        (translateGFrom (n := n) i x).count g + (translateG (n := n) y).count g := by
  intro m
  induction m with
  | zero =>
    intro i x hx
    have hx0 : x = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hx)
    subst hx0
    cases y with
    | nil => simp [translateGFrom, translateG, DynamicCircuit.identity]
    | cons y0 ys =>
      have hp : pairHead? (n := n) i y0 = none := pairHead?_none i hy
      simp [translateGFrom, translateG, hp]
  | succ m ih =>
    intro i x hx
    cases x with
    | nil =>
      cases y with
      | nil => simp [translateGFrom, translateG, DynamicCircuit.identity]
      | cons y0 ys =>
        have hp : pairHead? (n := n) i y0 = none := pairHead?_none i hy
        simp [translateGFrom, translateG, hp]
    | cons j rest =>
      have hlen : rest.length ≤ m := by simpa using hx
      cases hp : pairHead? (n := n) i j with
      | none =>
        have e := ih j rest hlen
        simp only [List.cons_append, translateGFrom, hp, DynamicCircuit.count, e]
        omega
      | some c =>
        cases rest with
        | nil =>
          cases y with
          | nil => simp [translateGFrom, translateG, hp, DynamicCircuit.identity]
          | cons y0 ys => simp [translateGFrom, translateG, hp]
        | cons k rest' =>
          have e := ih k rest' (by simp at hlen; omega)
          simp only [List.cons_append, translateGFrom, hp, DynamicCircuit.count, e]
          omega

/-- **Additivity of the gate count** over a boundary whose right side is `headSafe`. -/
theorem count_append {a : ℕ} (g : PrimitiveGate a) (x y : List GInstr)
    (h : headSafe y = true) :
    (translateG (n := n) (x ++ y)).count g =
      (translateG (n := n) x).count g + (translateG (n := n) y).count g := by
  cases x with
  | nil => simp [translateG, DynamicCircuit.identity]
  | cons i x => exact count_from_append g y h x.length i x le_rfl

/-- The list is nonempty and does not start with a possible second half of an L-P1 pair. -/
def headSafeNE : List GInstr → Bool
  | [] => false
  | j :: _ => notSecond j

theorem headSafe_flatten : ∀ L : List (List GInstr), L.all headSafeNE = true →
    headSafe L.flatten = true
  | [], _ => rfl
  | [] :: _, h => by simp [headSafeNE] at h
  | (j :: x) :: L, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact h.1

/-- **Additivity over a list of parts**, each nonempty and not starting with a second half. -/
theorem count_flatten {a : ℕ} (g : PrimitiveGate a) : ∀ L : List (List GInstr),
    L.all headSafeNE = true →
    (translateG (n := n) L.flatten).count g =
      (L.map fun x ↦ (translateG (n := n) x).count g).sum
  | [], _ => by simp [translateG, DynamicCircuit.identity]
  | x :: L, h => by
    have h' : L.all headSafeNE = true := by
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact h.2
    rw [List.flatten_cons, count_append g x L.flatten (headSafe_flatten L h'),
      count_flatten g L h', List.map_cons, List.sum_cons]

end G5P2Proof

#print axioms G5P2Proof.count_append
#print axioms G5P2Proof.count_flatten
