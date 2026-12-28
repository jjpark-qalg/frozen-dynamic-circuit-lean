/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

What the regions of `WordChk.lean` mean in the model (`G4BrSpec.wordOf`, `A2BTSpec.vOfC`).

* `cell_arith` — `U / 2^w = rowStart r / 2^w + m` with `m < rowCnt r` puts `U` in cell `m` of row
  `r`: `rowOf U = r`, `cellIndex U = rowOff r + m` (from the `G4BrProof.rowOf_props` and a kernel
  check of the 80 rows, `rowOK_all`).
* `region_sem` — if the bit tables `U i` hold, at the key `k`, the bits of the front-end register
  `uReg A`, and the indicator of a region is set at `k`, then `wordOf A` and `vOfC A` are the word
  and the barrel control of that region.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.WordChk
public import QuantumComputationSpecs.A5MSpec.M.G4BrProof.Arith

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP2Spec.M40 (rowStart rowW rowOff rowV zSrc rowOf cellIndex bitN)
open G4BrSpec (cellWord uReg uLow flag wordOf)
open A2BTSpec (vOfC parU)

/-! ## Folds of tables -/

theorem foldl_and_testBit (f : ℕ → ℕ) (k : ℕ) : ∀ (L : List ℕ) (a : ℕ),
    (L.foldl (fun acc j ↦ acc &&& f j) a).testBit k = (a.testBit k && L.all fun j ↦ (f j).testBit k)
  | [], a => by simp
  | j :: L, a => by
      rw [List.foldl_cons, foldl_and_testBit f k L, Nat.testBit_and, List.all_cons, Bool.and_assoc]

theorem foldl_or_testBit {α : Type} (f : α → ℕ) (k : ℕ) : ∀ (L : List α) (a : ℕ),
    (L.foldl (fun acc r ↦ acc ||| f r) a).testBit k = (a.testBit k || L.any fun r ↦ (f r).testBit k)
  | [], a => by simp
  | r :: L, a => by
      rw [List.foldl_cons, foldl_or_testBit f k L, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem bxor_false (a b : Bool) (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- the indicator of `u / 2^w = q` is set only where the bit tables agree with the bits of `q` -/
theorem indT_bit (ones : ℕ) (U : ℕ → ℕ) (w q k : ℕ) (h : (indT ones U w q).testBit k = true) :
    ∀ j < 24 - w, (U (w + j)).testBit k = q.testBit j := by
  have h' := (foldl_and_testBit (fun j ↦ if q.testBit j then U (w + j) else ones ^^^ U (w + j)) k
    (List.range (24 - w)) ones).symm.trans h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
  obtain ⟨ho, h'⟩ := h'
  intro j hj
  have h2 := h' j hj
  by_cases hb : q.testBit j = true
  · rw [if_pos hb] at h2
    rw [h2, hb]
  · rw [if_neg hb, Nat.testBit_xor, ho] at h2
    simp only [Bool.not_eq_true] at hb
    rw [hb]
    simpa using h2

/-! ## Rows and cells -/

/-- per-row facts: the row is a union of whole cells inside `[0, 2^23)` and the later rows start
after its end -/
def rowOK (r : ℕ) : Bool :=
  decide (rowStart.getD r 0 % 2 ^ rowW.getD r 0 = 0) && decide (rowEnd r % 2 ^ rowW.getD r 0 = 0) &&
  decide (rowStart.getD r 0 ≤ rowEnd r) && decide (rowEnd r ≤ 2 ^ 23) &&
  decide (rowW.getD r 0 ≤ 23) &&
  (List.range 80).all fun i ↦ decide (i ≤ r ∨ rowEnd r ≤ rowStart.getD i 0)

theorem rowOK_all : ∀ r, r < 80 → rowOK r = true := by decide +kernel

/-- the row as multiples of the cell width -/
theorem row_se (r : ℕ) (hr : r < 80) : ∃ s e, rowStart.getD r 0 = 2 ^ rowW.getD r 0 * s ∧
    rowEnd r = 2 ^ rowW.getD r 0 * e ∧ rowCnt r = e - s ∧ 2 ^ rowW.getD r 0 * e ≤ 2 ^ 23 ∧
    rowW.getD r 0 ≤ 23 ∧ ∀ i, i < 80 → i ≤ r ∨ 2 ^ rowW.getD r 0 * e ≤ rowStart.getD i 0 := by
  have hk := rowOK_all r hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hk
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, h6⟩ := hk
  have hP : 0 < 2 ^ rowW.getD r 0 := Nat.two_pow_pos _
  have e1 : rowStart.getD r 0 = 2 ^ rowW.getD r 0 * (rowStart.getD r 0 / 2 ^ rowW.getD r 0) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
  have e2 : rowEnd r = 2 ^ rowW.getD r 0 * (rowEnd r / 2 ^ rowW.getD r 0) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)).symm
  refine ⟨_, _, e1, e2, ?_, ?_, h5, ?_⟩
  · unfold rowCnt
    conv_lhs => rw [e1, e2, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hP]
  · rw [← e2]
    exact h4
  · intro i hi
    rw [← e2]
    exact h6 i hi

/-- the cell quotient fits in `23 - w` bits -/
theorem cell_q (r m : ℕ) (hr : r < 80) (hm : m < rowCnt r) :
    rowStart.getD r 0 / 2 ^ rowW.getD r 0 + m < 2 ^ (23 - rowW.getD r 0) ∧ rowW.getD r 0 ≤ 23 := by
  obtain ⟨s, e, e1, -, e3, h4, h5, -⟩ := row_se r hr
  refine ⟨?_, h5⟩
  have hP : 0 < 2 ^ rowW.getD r 0 := Nat.two_pow_pos _
  rw [e1, Nat.mul_div_cancel_left _ hP]
  rw [e3] at hm
  have h23 : 2 ^ rowW.getD r 0 * 2 ^ (23 - rowW.getD r 0) = 2 ^ 23 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hlt : 2 ^ rowW.getD r 0 * (s + m) < 2 ^ rowW.getD r 0 * 2 ^ (23 - rowW.getD r 0) := by
    rw [h23]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show s + m < e by omega) hP) h4
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **the cell of `U`** -/
theorem cell_arith (r m U : ℕ) (hr : r < 80) (hm : m < rowCnt r)
    (hq : U / 2 ^ rowW.getD r 0 = rowStart.getD r 0 / 2 ^ rowW.getD r 0 + m) :
    U < 2 ^ 23 ∧ rowOf U = r ∧ cellIndex U = rowOff.getD r 0 + m := by
  obtain ⟨s, e, e1, -, e3, h4, -, h6⟩ := row_se r hr
  have hP : 0 < 2 ^ rowW.getD r 0 := Nat.two_pow_pos _
  rw [e3] at hm
  have hq' : U / 2 ^ rowW.getD r 0 = s + m := by
    rw [hq]
    conv_lhs => rw [e1, Nat.mul_div_cancel_left _ hP]
  have hlo : 2 ^ rowW.getD r 0 * (s + m) ≤ U := by
    rw [← hq']
    exact Nat.mul_div_le U _
  have hhi : U < 2 ^ rowW.getD r 0 * (s + m + 1) := by
    rw [← hq']
    exact Nat.lt_mul_div_succ U hP
  have hle : 2 ^ rowW.getD r 0 * (s + m + 1) ≤ 2 ^ rowW.getD r 0 * e :=
    Nat.mul_le_mul_left _ (by omega)
  have hS : rowStart.getD r 0 ≤ U := by
    rw [e1]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hlo
  have hE : U < 2 ^ rowW.getD r 0 * e := lt_of_lt_of_le hhi hle
  obtain ⟨p1, p2, p3⟩ := G4BrProof.rowOf_props U
  have hrow : rowOf U = r := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact p3 r hlt hr hS
    · have h80 : rowOf U < 80 := by omega
      have hst : rowStart.getD (rowOf U) 0 ≤ U := by
        rcases p1 with h0 | h0
        · omega
        · exact h0
      rcases h6 (rowOf U) h80 with h7 | h7
      · omega
      · exact absurd (lt_of_lt_of_le hE h7) (Nat.not_lt.mpr hst)
  refine ⟨lt_of_lt_of_le hE h4, hrow, ?_⟩
  unfold cellIndex
  simp only []
  rw [hrow]
  have e5 : (U - rowStart.getD r 0) / 2 ^ rowW.getD r 0 = m := by
    conv_lhs => rw [e1, Nat.sub_mul_div, hq', Nat.add_sub_cancel_left]
  rw [e5]

/-! ## The model on a region -/

theorem uReg_lt' (A : ℕ) : uReg A < 2 ^ 24 := Nat.mod_lt _ (by positivity)

/-- bit `i < 23` of `uLow` is bit `i` of the front-end register -/
theorem bitN_uLow (A i : ℕ) (hi : i < 23) : bitN (uLow A) i = ((uReg A).testBit i).toNat := by
  unfold bitN uLow
  rw [← Nat.toNat_testBit, Nat.testBit_mod_two_pow]
  simp [hi]

/-- the flag path -/
theorem flag_sem (A : ℕ) (h23 : (uReg A).testBit 23 = true) :
    wordOf A = 0 ∧ vOfC A = 2 * ((uReg A).testBit 18 ^^ (uReg A).testBit 19 ^^
      (uReg A).testBit 21 ^^ (uReg A).testBit 22).toNat := by
  have hu := uReg_lt' A
  have hf : flag A = 1 := by
    unfold flag
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h23
    omega
  refine ⟨by unfold wordOf; rw [if_pos hf], ?_⟩
  unfold vOfC parU
  rw [if_pos hf, bitN_uLow A 18 (by omega), bitN_uLow A 19 (by omega), bitN_uLow A 21 (by omega),
    bitN_uLow A 22 (by omega)]
  cases (uReg A).testBit 18 <;> cases (uReg A).testBit 19 <;> cases (uReg A).testBit 21 <;>
    cases (uReg A).testBit 22 <;> rfl

/-- a cell -/
theorem cell_sem (A r m : ℕ) (hr : r < 80) (hm : m < rowCnt r)
    (hb : ∀ j < 24 - rowW.getD r 0, (uReg A).testBit (rowW.getD r 0 + j) =
      (rowStart.getD r 0 / 2 ^ rowW.getD r 0 + m).testBit j) :
    wordOf A = cellWord.getD (rowOff.getD r 0 + m) 0 ∧ vOfC A = rowV.getD r 0 := by
  have hu := uReg_lt' A
  obtain ⟨hq, hw⟩ := cell_q r m hr hm
  have hdiv : uReg A / 2 ^ rowW.getD r 0 = rowStart.getD r 0 / 2 ^ rowW.getD r 0 + m := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.add_comm j]
    by_cases hj : j < 24 - rowW.getD r 0
    · exact hb j hj
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by omega) (by omega)))]
  obtain ⟨hU, hrow, hcell⟩ := cell_arith r m (uReg A) hr hm hdiv
  have hf : ¬ flag A = 1 := by
    unfold flag
    omega
  have hl : uLow A = uReg A := by
    unfold uLow
    exact Nat.mod_eq_of_lt hU
  refine ⟨?_, ?_⟩
  · unfold wordOf
    rw [if_neg hf, hl, hcell]
  · unfold vOfC
    rw [if_neg hf, hl, hrow]

/-- **the model on a region** (see the header) -/
theorem region_sem (ones : ℕ) (U : ℕ → ℕ) (k A : ℕ) (ho : ones.testBit k = true)
    (hU : ∀ i < 24, (U i).testBit k = (uReg A).testBit i)
    (r : ℕ × ℕ × ℕ) (hr : r ∈ regions ones U) (hk : r.1.testBit k = true) :
    wordOf A = r.2.1 ∧ vOfC A = r.2.2 := by
  unfold regions at hr
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨r0, hr0, m, hm, rfl⟩
  · simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hk
    rw [hU 23 (by omega), hU 18 (by omega), hU 19 (by omega), hU 21 (by omega),
      hU 22 (by omega)] at hk
    obtain ⟨h23, hp⟩ := hk
    obtain ⟨hw, hv⟩ := flag_sem A h23
    refine ⟨hw, ?_⟩
    rw [hv, hp]
    rfl
  · simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hk
    rw [hU 23 (by omega), hU 18 (by omega), hU 19 (by omega), hU 21 (by omega),
      hU 22 (by omega), ho] at hk
    obtain ⟨h23, hp⟩ := hk
    obtain ⟨hw, hv⟩ := flag_sem A h23
    refine ⟨hw, ?_⟩
    have hp' : ((uReg A).testBit 18 ^^ (uReg A).testBit 19 ^^ (uReg A).testBit 21 ^^
        (uReg A).testBit 22) = false := by simpa using hp
    rw [hv, hp']
    rfl
  · dsimp only at hk ⊢
    have hb := indT_bit ones U _ _ k hk
    refine cell_sem A r0 m hr0 hm fun j hj ↦ ?_
    rw [← hU (rowW.getD r0 0 + j) (by omega)]
    exact hb j hj

end A2BTProof
