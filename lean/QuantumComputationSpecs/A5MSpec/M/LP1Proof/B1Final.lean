/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step (b) for B1 — values on valid inputs: the two ripple adders, the incrementer, the two
comparators, and `runL ps = g`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Main

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Proof.B1

open LP1Spec LP1Proof

/-! ## Syntactic certificates (checked by the kernel) -/

def Zf (j : ℕ) : List ℕ :=
  if j < 5 then fx (fx [24, 43 + j] [recW (99 + j)]) (List.range' 109 j)
  else if j = 5 then fx [24, 48] (List.range' 109 5) else fx [24, 49] [114]
def Ef (j : ℕ) : List ℕ := if j = 0 then List.range' 115 18 else [132 + j]
def Sf (j : ℕ) : List ℕ := fx (fx [24, 25 + j] [recW (81 + j)]) (List.range' 115 j)
def D1 (j : ℕ) : List ℕ := fx (List.range' 139 j) (108 :: List.range' 115 5)
def D2 (j : ℕ) : List ℕ := fx (List.range' 149 j) [108]
def c0l : List ℕ :=
  [79, 98, 97, 67, 83, 96, 95, 94, 60, 62, 61, 66, 65, 99, 75, 59, 58, 56, 102, 103, 54, 104, 105]

theorem stF_lo : ∀ j < 18, gs stF (25 + j) = Sf j := by decide +kernel
theorem stF_hi : ∀ j < 7, gs stF (43 + j) = fx (Zf j) (Ef j) := by decide +kernel
theorem stF_102 : gs stF 102 = fx (fx (List.range' 115 5) (D2 5)) [108] := by decide +kernel
theorem stF_107 : gs stF 107 = fx (fx (List.range' 115 15) (D1 10)) [108] := by decide +kernel
theorem stF_other : ∀ w < 108, ¬(25 ≤ w ∧ w < 50) → w ≠ 102 → w ≠ 107 →
    gs stF w = if w ∈ c0l ∨ w ∈ [51, 52, 53, 101, 106, 107] then [] else [w] := by decide +kernel

theorem TL : ∀ j < 18, T[115 + j]? = some (.mul (fx [24, 25 + j] (List.range' 115 j))
      (fx [recW (81 + j)] (List.range' 115 j))) ∧
    ∀ i ∈ fx [24, 25 + j] (List.range' 115 j) ++ fx [recW (81 + j)] (List.range' 115 j),
      i < 115 + j := by decide +kernel
theorem TH : ∀ j < 5, T[109 + j]? = some (.mul (fx [24, 43 + j] (List.range' 109 j))
      (fx [recW (99 + j)] (List.range' 109 j))) ∧
    ∀ i ∈ fx [24, 43 + j] (List.range' 109 j) ++ fx [recW (99 + j)] (List.range' 109 j),
      i < 109 + j := by decide +kernel
theorem T114 : T[114]? = some (.mul (List.range' 109 5) [24, 48]) ∧
    ∀ i ∈ List.range' 109 5 ++ [24, 48], i < 114 := by decide +kernel
theorem TE : ∀ j < 6, T[133 + j]? = some (.mul (Ef j) (Zf j)) ∧
    ∀ i ∈ Ef j ++ Zf j, i < 133 + j := by decide +kernel
theorem TC1 : ∀ j < 10, T[139 + j]? = some (.mul (fx (Sf (5 + j)) (D1 j))
      (fx [recW (86 + j), 108] (D1 j))) ∧
    ∀ i ∈ fx (Sf (5 + j)) (D1 j) ++ fx [recW (86 + j), 108] (D1 j), i < 139 + j := by
  decide +kernel
theorem TC2 : ∀ j < 5, T[149 + j]? = some (.mul (fx (Sf j) (D2 j))
      (fx [recW (81 + j), 108] (D2 j))) ∧
    ∀ i ∈ fx (Sf j) (D2 j) ++ fx [recW (81 + j), 108] (D2 j), i < 149 + j := by decide +kernel

theorem fev_range'_succ (β : BitAssignment 108) (s n : ℕ) :
    fev T β (List.range' s (n + 1)) = fev T β (List.range' s n) + av T β (s + n) := by
  rw [List.range'_concat, fev_append]; simp [fev]

theorem inc_id : ∀ x c : ZMod 2, c * x = c + (x + c) * (0 + c) := by decide
theorem inc_id' : ∀ x c : ZMod 2, x * c = c + (x + c) * (0 + c) := by decide

section Values

variable (β₀ : BitAssignment 108)

def xv (j : ℕ) : ZMod 2 := fev T β₀ [24, 25 + j]
def yv (j : ℕ) : ZMod 2 := if j < 23 then fev T β₀ [recW (81 + j)] else 0
def cL (j : ℕ) : ZMod 2 := fev T β₀ (List.range' 115 j)
def ch (j : ℕ) : ZMod 2 :=
  if j ≤ 5 then fev T β₀ (List.range' 109 j) else if j = 6 then av T β₀ 114
  else xv β₀ 24 * av T β₀ 114
def zv (j : ℕ) : ZMod 2 := xv β₀ (18 + j) + yv β₀ (18 + j) + ch β₀ j
def ee : ℕ → ZMod 2
  | 0 => cL β₀ 18
  | j + 1 => ee j * zv β₀ j

theorem fev_Sf (j : ℕ) (hj : j < 23) : fev T β₀ (Sf j) = xv β₀ j + yv β₀ j + cL β₀ j := by
  rw [Sf, fev_fx, fev_fx, xv, yv, if_pos hj, cL]

theorem chainL : ∀ j < 18, cL β₀ (j + 1) = cL β₀ j + (xv β₀ j + cL β₀ j) * (yv β₀ j + cL β₀ j) := by
  intro j hj
  rw [cL, fev_range'_succ, av_mul β₀ _ _ _ (TL j hj).1 (TL j hj).2, fev_fx, fev_fx, yv,
    if_pos (by omega)]
  rfl

theorem chainH : ∀ j < 7, ch β₀ (j + 1) =
    ch β₀ j + (xv β₀ (18 + j) + ch β₀ j) * (yv β₀ (18 + j) + ch β₀ j) := by
  intro j hj
  by_cases h5 : j < 5
  · have e1 : ch β₀ (j + 1) = fev T β₀ (List.range' 109 (j + 1)) := if_pos (by omega)
    have e2 : ch β₀ j = fev T β₀ (List.range' 109 j) := if_pos (by omega)
    rw [e1, e2, fev_range'_succ, av_mul β₀ _ _ _ (TH j h5).1 (TH j h5).2, fev_fx, fev_fx, yv,
      if_pos (by omega), xv, show 25 + (18 + j) = 43 + j by omega,
      show 81 + (18 + j) = 99 + j by omega]
  · by_cases h6 : j = 5
    · subst h6
      have e1 : ch β₀ 6 = av T β₀ 114 := rfl
      have e2 : ch β₀ 5 = fev T β₀ (List.range' 109 5) := rfl
      rw [e1, e2, av_mul β₀ _ _ _ T114.1 T114.2, show yv β₀ (18 + 5) = 0 from rfl]
      exact inc_id _ _
    · have h6' : j = 6 := by omega
      subst h6'
      have e1 : ch β₀ 7 = xv β₀ 24 * av T β₀ 114 := rfl
      have e2 : ch β₀ 6 = av T β₀ 114 := rfl
      rw [e1, e2, show yv β₀ (18 + 6) = 0 from rfl]
      exact inc_id' _ _

theorem fev_Zf (j : ℕ) (hj : j < 7) : fev T β₀ (Zf j) = zv β₀ j := by
  unfold Zf zv
  by_cases h5 : j < 5
  · rw [if_pos h5, fev_fx, fev_fx, xv, yv, if_pos (by omega), ch, if_pos (by omega),
      show 25 + (18 + j) = 43 + j by omega, show 81 + (18 + j) = 99 + j by omega]
  · by_cases h6 : j = 5
    · subst h6
      rw [if_neg h5, if_pos rfl, fev_fx, show yv β₀ (18 + 5) = 0 from rfl, add_zero]
      rfl
    · have h6' : j = 6 := by omega
      subst h6'
      rw [if_neg h5, if_neg h6, fev_fx, show yv β₀ (18 + 6) = 0 from rfl, add_zero]
      simp [xv, ch, fev]

theorem av_E : ∀ j < 6, av T β₀ (133 + j) = ee β₀ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [av_mul β₀ _ _ _ (TE 0 (by omega)).1 (TE 0 (by omega)).2, fev_Zf β₀ 0 (by omega)]
    rfl
  | succ i ih =>
    intro hi
    rw [av_mul β₀ _ _ _ (TE (i + 1) hi).1 (TE (i + 1) hi).2, fev_Zf β₀ (i + 1) (by omega)]
    have : fev T β₀ (Ef (i + 1)) = ee β₀ (i + 1) := by
      rw [Ef, if_neg (by omega), show 132 + (i + 1) = 133 + i by omega]
      simp only [fev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact ih (by omega)
    rw [this]; rfl

theorem fev_Ef (j : ℕ) (hj : j < 7) : fev T β₀ (Ef j) = ee β₀ j := by
  rcases j with _ | i
  · rfl
  · rw [Ef, if_neg (by omega), show 132 + (i + 1) = 133 + i by omega]
    simp only [fev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact av_E β₀ i (by omega)

/-- Final value of `b` bit `j`. -/
def vb (j : ℕ) : ZMod 2 :=
  if j < 18 then xv β₀ j + yv β₀ j + cL β₀ j else zv β₀ (j - 18) + ee β₀ (j - 18)

theorem fev_stF_b (j : ℕ) (hj : j < 25) : fev T β₀ (gs stF (25 + j)) = vb β₀ j := by
  unfold vb
  by_cases h : j < 18
  · rw [if_pos h, stF_lo j h, fev_Sf β₀ j (by omega)]
  · rw [if_neg h, show 25 + j = 43 + (j - 18) by omega, stF_hi (j - 18) (by omega), fev_fx,
      fev_Zf β₀ _ (by omega), fev_Ef β₀ _ (by omega)]

theorem q102_zero : fev T β₀ (gs stF 102) = 0 := by
  have hd := comparator (xv β₀) (yv β₀) (cL β₀) (fun j ↦ fev T β₀ (D2 j)) 5
    (fun j hj ↦ chainL β₀ j (by omega))
    (by
      intro j hj
      try simp only
      rw [D2, D2, fev_fx, fev_fx, fev_range'_succ, av_mul β₀ _ _ _ (TC2 j hj).1 (TC2 j hj).2,
        fev_fx, fev_fx, fev_Sf β₀ j (by omega), D2, fev_fx]
      simp only [fev_cons, fev_nil, av_one, yv, if_pos (show j < 23 by omega)]
      ring)
    (by simp [D2, fx, fev, av_one, cL])
  try simp only at hd
  rw [stF_102, fev_fx, fev_fx, hd]
  simp only [fev_cons, fev_nil, av_one, cL]
  generalize fev T β₀ (List.range' 115 5) = a
  ring_nf
  rcases bit_cases a with h | h <;> subst h <;> decide

theorem q107_zero : fev T β₀ (gs stF 107) = 0 := by
  have hd := comparator (fun j ↦ xv β₀ (5 + j)) (fun j ↦ yv β₀ (5 + j)) (fun j ↦ cL β₀ (5 + j))
    (fun j ↦ fev T β₀ (D1 j)) 10
    (fun j hj ↦ chainL β₀ (5 + j) (by omega))
    (by
      intro j hj
      try simp only
      rw [D1, D1, fev_fx, fev_fx, fev_range'_succ, av_mul β₀ _ _ _ (TC1 j hj).1 (TC1 j hj).2,
        fev_fx, fev_fx, fev_Sf β₀ (5 + j) (by omega), D1, fev_fx]
      simp only [fev_cons, fev_nil, av_one, yv, if_pos (show 5 + j < 23 by omega),
        show 81 + (5 + j) = 86 + j by omega]
      ring)
    (by simp [D1, fx, fev, av_one, cL]; ring)
  try simp only at hd
  rw [stF_107, fev_fx, fev_fx, hd]
  simp only [fev_cons, fev_nil, av_one, cL]
  generalize fev T β₀ (List.range' 115 (5 + 10)) = a
  rcases bit_cases a with h | h <;> subst h <;> decide

end Values

end LP1Proof.B1
