/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Symbolic part of the bridge `G4BrSpec.zReg = LP2Spec.M40.z40` (path B).

Everything here is conditional on the two kernel-checked facts (`cellOK` on the 342 cells, `SdR` on
the 89 table indices), which are hypotheses of `zRegMag_eq` and are proved in `SdRange*` /
`CellCheck`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G4BrProof.SdData

@[expose] public section

set_option linter.style.longLine false

namespace G4BrProof

open LP2Spec.M40
open G4BrSpec

/-! ## The register arithmetic (wrap of the lo register, borrow from the hi register, constant sign) -/

/-- If the lo field is `l` modulo `2^12`, the hi field is `h` modulo `2^6`, the lo register stays in the signed
12-bit range after `s` is added and `l + 2^11 h + s` is in `[-2^17, 0)`, then the register-level `acc1` is
`l + 2^11 h + s`.  (`X` = lo register after the `KPRE` pre-set, `H` = hi field, `s` = inner rows.) -/
theorem acc1_arith (X H : ℕ) (s l h : ℤ)
    (hl : ((X : ℤ) + 1023 - l) % 4096 = 0) (hh : ((H : ℤ) - h) % 64 = 0)
    (h1 : -2048 ≤ l + s) (h2 : l + s < 2048)
    (h3 : -131072 ≤ l + 2048 * h + s) (h4 : l + 2048 * h + s < 0) :
    -(2 ^ 17 : ℤ)
      + ((((H : ℤ) - ((if 2 ^ 11 ≤ (((X : ℤ) + (1023 : ℕ) + s) % 2 ^ 12).toNat then 1 else 0 : ℕ) : ℤ)) % 2 ^ 6).toNat : ℤ) * 2 ^ 11
      + (((((X : ℤ) + (1023 : ℕ) + s) % 2 ^ 12).toNat % 2 ^ 11 : ℕ) : ℤ) = l + 2048 * h + s := by
  split_ifs <;> omega

/-- the facts a cell that passes `cellOK` gives, for an inner-row value inside the table range -/
theorem cell_facts (c zi : ℕ) (hc : cellOK c = true) (hs : sdChk (cellK.getD c 0) zi = true) :
    wC0 (cellWord.getD c 0) * 2 ^ 4 + wC0f (cellWord.getD c 0) = cellC0.getD c 0 ∧
      acc1Reg (cellWord.getD c 0) zi = -(cellC1N.getD c 0 : ℤ) + sdRows (cellC2.getD c 0) zi := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hw2⟩, hc2⟩, hc0⟩, hL⟩, hmod⟩, hhi⟩, hlo⟩, hneg⟩ := hc
  simp only [sdChk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨hc0, ?_⟩
  rw [hc2, ← hw2]
  rw [← hw2] at hs1 hs2
  unfold cellL at hL hmod hhi
  unfold acc1Reg hiReg loNeg loReg
  generalize sdRows (wC2 (cellWord.getD c 0)) zi = s at *
  generalize wLo (cellWord.getD c 0) = X at *
  generalize wHi (cellWord.getD c 0) = H at *
  generalize sdLo (cellK.getD c 0) = lo at *
  generalize sdHi (cellK.getD c 0) = hi at *
  generalize cellC1N.getD c 0 = N at *
  have key := acc1_arith X H s (((X : ℤ) + 1023 + lo + 2048) % 4096 - 2048 - lo)
    ((-(N : ℤ) - (((X : ℤ) + 1023 + lo + 2048) % 4096 - 2048 - lo)) / 2048)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show (mconstNeg : ℕ) = 1023 from rfl]
  rw [key]
  omega

/-! ## Row and cell selection -/

/-- the fold of `rowOf`: the result is the last index `< n` that satisfies `p` (or 0) -/
theorem lastIdx (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((List.range n).foldl (fun acc i => if p i then i else acc) 0 = 0 ∨
        p ((List.range n).foldl (fun acc i => if p i then i else acc) 0)) ∧
      ((List.range n).foldl (fun acc i => if p i then i else acc) 0 = 0 ∨
        (List.range n).foldl (fun acc i => if p i then i else acc) 0 < n) ∧
      ∀ i, (List.range n).foldl (fun acc i => if p i then i else acc) 0 < i → i < n → ¬ p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨a, b, c⟩ := ih
    by_cases hp : p n
    · rw [if_pos hp]
      exact ⟨Or.inr hp, Or.inr (Nat.lt_succ_self n), fun i h1 h2 => by omega⟩
    · rw [if_neg hp]
      refine ⟨a, b.imp id (fun h => Nat.lt_succ_of_lt h), fun i h1 h2 => ?_⟩
      rcases Nat.lt_or_ge i n with h | h
      · exact c i h1 h
      · rw [show i = n by omega]; exact hp

/-- `rowOf U` is the last row whose start is `≤ U` -/
theorem rowOf_props (U : ℕ) :
    (rowOf U = 0 ∨ rowStart.getD (rowOf U) 0 ≤ U) ∧ (rowOf U = 0 ∨ rowOf U < 80) ∧
      ∀ i, rowOf U < i → i < 80 → ¬ rowStart.getD i 0 ≤ U :=
  lastIdx (fun i => rowStart.getD i 0 ≤ U) 80

/-- per-row bound: the last cell of row `r` (row end = next row start, or `2^23`) has index `< 342` -/
def rowBound (r : ℕ) : Bool :=
  decide (rowOff.getD r 0
    + ((if r + 1 < 80 then rowStart.getD (r + 1) 0 else 2 ^ 23) - 1 - rowStart.getD r 0) / 2 ^ rowW.getD r 0 < 342)

theorem rowBound_all : ∀ r, r < 80 → rowBound r = true := by decide +kernel

theorem rowStart_zero : rowStart.getD 0 0 = 0 := by decide +kernel

/-- every `U < 2^23` falls in one of the 342 cells -/
theorem cellIndex_lt (U : ℕ) (hU : U < 2 ^ 23) : cellIndex U < 342 := by
  obtain ⟨h1, h2, h3⟩ := rowOf_props U
  unfold cellIndex
  simp only []
  generalize rowOf U = r at *
  have hr : r < 80 := by omega
  have hb := rowBound_all r hr
  simp only [rowBound, decide_eq_true_eq] at hb
  have hlo : rowStart.getD r 0 ≤ U := by
    rcases h1 with h | h
    · rw [h, rowStart_zero]; exact Nat.zero_le _
    · exact h
  have hhi : U < (if r + 1 < 80 then rowStart.getD (r + 1) 0 else 2 ^ 23) := by
    split_ifs with h
    · have := h3 (r + 1) (Nat.lt_succ_self r) h
      omega
    · exact hU
  have hd : (U - rowStart.getD r 0) / 2 ^ rowW.getD r 0 ≤
      ((if r + 1 < 80 then rowStart.getD (r + 1) 0 else 2 ^ 23) - 1 - rowStart.getD r 0) / 2 ^ rowW.getD r 0 :=
    Nat.div_le_div_right (by omega)
  omega

/-! ## The window -/

theorem win_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (n : ℕ) :
    (List.range n).foldl (fun acc k => acc + f k * 2 ^ k) 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : f n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (hf n)
    rw [pow_succ]
    omega

theorem bitN_le (x i : ℕ) : bitN x i ≤ 1 := by
  unfold bitN
  omega

/-- the window has 16 bits -/
theorem zWin_lt (U v : ℕ) : zWin U v < 2 ^ 16 :=
  win_lt (fun k => bitN U ((zSrc.getD v #[]).getD k 0)) (fun _ => bitN_le _ _) 16

/-! ## Magnitude level -/

/-- the flag path (`Y = 0`): the register-level magnitude output is 0 -/
theorem zRegMag_zero : zRegMag 0 = 0 := by decide +kernel

/-- cell evaluation: register level = integer model, for every `U < 2^23` -/
theorem evalReg_eq_gOut (hcell : ∀ c, c < 342 → cellOK c = true) (hsd : ∀ k, k < nK → SdR k)
    (U : ℕ) (hU : U < 2 ^ 23) :
    evalReg U (rowV.getD (rowOf U) 0) (cellWord.getD (cellIndex U) 0) = gOut U := by
  have hc := hcell (cellIndex U) (cellIndex_lt U hU)
  have hk : cellK.getD (cellIndex U) 0 < nK := by
    have := hc
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1.1.1.1
  have hz : zWin U (rowV.getD (rowOf U) 0) / 2 ^ 6 < 1024 := by
    have := zWin_lt U (rowV.getD (rowOf U) 0)
    omega
  obtain ⟨e0, e1⟩ := cell_facts (cellIndex U) _ hc (hsd _ hk _ hz)
  unfold evalReg gOut
  simp only []
  rw [e0, e1]

/-- **magnitude-level bridge (ℤ, no modulus):** `zRegMag A = zMag A` for every `A ≤ 2^23` -/
theorem zRegMag_eq (hcell : ∀ c, c < 342 → cellOK c = true) (hsd : ∀ k, k < nK → SdR k)
    (A : ℕ) (hA : A ≤ 2 ^ 23) : zRegMag A = zMag A := by
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · subst h0
    rw [zRegMag_zero]
    rfl
  · have hu : uReg A = 2 ^ 23 - A := by unfold uReg; omega
    have hf : ¬ flag A = 1 := by unfold flag; rw [hu]; omega
    have hl : uLow A = 2 ^ 23 - A := by unfold uLow; rw [hu]; omega
    unfold zRegMag zMag wordOf vOf
    rw [if_neg hf, if_neg hf, if_neg (by omega), hl,
      evalReg_eq_gOut hcell hsd (2 ^ 23 - A) (by omega)]

end G4BrProof
