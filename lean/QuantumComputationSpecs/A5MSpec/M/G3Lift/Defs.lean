/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The definitions of `G3Lift/Statement.lean`, verbatim (same names, same bodies), in the proof
environment (imports the proved L-P1 modules instead of the statement modules).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.BAddC0

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G3Lift

open LP1Spec

def NaiveG5' : Prop :=
  ∀ {n k a : ℕ} (rT : QRegister k n) (rA : QRegister a n) (hd : rT.DisjointWires rA)
    (f : Equiv.Perm (Fin (2 ^ k))) (P : DynamicCircuit ℕ n)
    (g : BitAssignment n → BitAssignment n) (wr : ℕ → Prop),
    (∀ β, (∀ j, β (rA j) = 0) → (∀ j, g β (rA j) = 0) ∧ localIdx rT (g β) = f (localIdx rT β)) →
    RealizesCleanOn P (fun β ↦ ∀ j, β (rA j) = 0) g wr →
    RealizesCleanSubroutine rT rA hd (permutationUnitary f) P.compile

open Classical in
noncomputable def mapGate {m n k : ℕ} (w : Fin m → Fin n) (g : PrimitiveGate k)
    (r : QRegister k m) : Circuit n :=
  if h : Function.Injective (fun i ↦ w (r i)) then .gate g ⟨⟨fun i ↦ w (r i), h⟩⟩
  else if hk : k ≤ n then .gate g ⟨Fin.castLEEmb hk⟩ else .identity

noncomputable def mapWiresC {m n : ℕ} (w : Fin m → Fin n) : Circuit m → Circuit n
  | .identity => .identity
  | .gate g r => mapGate w g r
  | .seq c₁ c₂ => .seq (mapWiresC w c₁) (mapWiresC w c₂)

noncomputable def mapWires {V : Type} {m n : ℕ} (w : Fin m → Fin n) :
    DynamicCircuit V m → DynamicCircuit V n
  | .circuit c => .circuit (mapWiresC w c)
  | .measure v r => .measure v (QRegister.singleton (w (r 0)))
  | @DynamicCircuit.qIf _ _ b _ t f => .qIf b (mapWires w t) (mapWires w f)
  | .seq p₁ p₂ => .seq (mapWires w p₁) (mapWires w p₂)

def pull {m n : ℕ} (w : Fin m → Fin n) (β : BitAssignment n) : BitAssignment m := fun i ↦ β (w i)

open Classical in
noncomputable def push {m n : ℕ} (w : Fin m → Fin n) (γ : BitAssignment m) (β : BitAssignment n) :
    BitAssignment n :=
  fun x ↦ if h : ∃ i, w i = x then γ h.choose else β x

noncomputable def liftMap {m n : ℕ} (w : Fin m → Fin n) (g : BitAssignment m → BitAssignment m) :
    BitAssignment n → BitAssignment n :=
  fun β ↦ push w (g (pull w β)) β

def placeFun {n : ℕ} (rData : QRegister 50 n) (rAnc : QRegister 58 n) : Fin 108 → Fin n :=
  fun q ↦ if h : q.val < 25 then rData ⟨25 + q.val, by omega⟩
    else if h' : q.val < 50 then rData ⟨q.val - 25, by omega⟩
    else rAnc ⟨q.val - 50, by omega⟩

end G3Lift
