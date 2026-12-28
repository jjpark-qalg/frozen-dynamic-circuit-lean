/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The general table circuit for every width `k` and every table: lookup, addition, lookup again.
-/
/-
table lookup + addition + lookup erase, for every width
`k ≥ 1` and every table `z : Fin (2^k) → Fin (2^k)`, on the arcsin-spec register shape.

Circuit `tprog` (classical reversible DSL `RProg` of `Sound.lean`):
1. `lookup`: for every address `a < 2^k` with a nonzero table entry: flip the address bits where
   `a` has a `0` (X gates), compute the AND of the `k` address bits into a chain of `k - 1` clean
   ancillas (`andC`, 4 T each), fan the AND out into the table register `t` with CNOTs at the `1`
   bits of `z a`, uncompute the chain by measurement (`andU`, 0 T), flip back.
   Net effect: `t ^= z(y)`.
2. Gidney adder `b += t (mod 2^k)` (its `k - 1` carries reuse the chain ancillas).
3. The same `lookup` again: `t ^= z(y)`, so `t` is clean again (XOR recompute, not a measurement
   erase).
Ancillas: `k` wires for `t`, `k - 1` wires for the AND chain / carries, total `2k - 1`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A5Q.Adder

@[expose] public section

open Operator Matrix QuantumComputation.Specs

set_option linter.unusedSimpArgs false

namespace A5Q.Lk

variable {n : ℕ}

/-! ## Bits of natural numbers -/

/-- Bit `i` of `a`, as an element of `ZMod 2`. -/
def bitZ (a i : ℕ) : ZMod 2 := ((a / 2 ^ i % 2 : ℕ) : ZMod 2)

theorem bitZ_succ (a i : ℕ) : bitZ a (i + 1) = bitZ (a / 2) i := by
  simp only [bitZ, pow_succ', Nat.div_div_eq_div_mul]

theorem bitZ_zero_val (a : ℕ) : (bitZ a 0).val = a % 2 := by
  simp [bitZ, ZMod.val_natCast]

theorem bitZ_zero_left (i : ℕ) : bitZ 0 i = 0 := by
  simp [bitZ]

theorem mod_two_mul (x P : ℕ) (hP : 0 < P) : x % 2 + 2 * (x / 2 % P) = x % (2 * P) := by
  have h := ripple_arith x 0 0 P hP
  simpa using h

theorem bval_bitZ (x k : ℕ) : bval (fun i ↦ bitZ x i) k = x % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bval, Nat.mod_one]
  | succ k ih =>
    simp only [bval_succ, bitZ_zero_val, bitZ_succ]
    rw [ih (x / 2), pow_succ', mod_two_mul _ _ (by positivity)]

theorem bval_eq_iff (f : ℕ → ZMod 2) (m a : ℕ) (ha : a < 2 ^ m) :
    bval f m = a ↔ ∀ i, i < m → f i = bitZ a i := by
  induction m generalizing f a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst this
    simp [bval]
  | succ m ih =>
    have ha2 : a / 2 < 2 ^ m := by
      rw [pow_succ] at ha
      omega
    have hv : (f 0).val ≤ 1 := by have := ZMod.val_lt (f 0); omega
    have hb0 : ∀ x : ZMod 2, x = bitZ a 0 ↔ x.val = a % 2 := by
      intro x
      rw [← bitZ_zero_val]
      exact ⟨fun h ↦ by rw [h], fun h ↦ ZMod.val_injective 2 h⟩
    rw [bval_succ]
    constructor
    · intro h
      have e1 : (f 0).val = a % 2 := by omega
      have e2 : bval (fun j ↦ f (j + 1)) m = a / 2 := by omega
      have e3 := (ih (fun j ↦ f (j + 1)) (a / 2) ha2).1 e2
      intro i hi
      rcases i with _ | i
      · exact (hb0 _).2 e1
      · rw [bitZ_succ]
        exact e3 i (by omega)
    · intro h
      have e1 : (f 0).val = a % 2 := (hb0 _).1 (h 0 (by omega))
      have e2 : bval (fun j ↦ f (j + 1)) m = a / 2 :=
        (ih (fun j ↦ f (j + 1)) (a / 2) ha2).2 fun i hi ↦ by
          rw [← bitZ_succ]
          exact h (i + 1) (by omega)
      omega

theorem z2_match : ∀ x b : ZMod 2, x + 1 + b = if x = b then 1 else 0 := by decide

theorem z2_restore : ∀ x b : ZMod 2, x + 1 + b + 1 + b = x := by decide

theorem prod_match (f g : ℕ → ZMod 2) (m : ℕ) :
    ∏ i ∈ Finset.range m, (f i + 1 + g i) = if ∀ i, i < m → f i = g i then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, z2_match]
    by_cases h1 : ∀ i, i < m + 1 → f i = g i
    · have h : ∀ i, i < m → f i = g i := fun i hi ↦ h1 i (by omega)
      rw [if_pos h, if_pos (h1 m (by omega)), if_pos h1, one_mul]
    · rw [if_neg h1]
      by_cases h : ∀ i, i < m → f i = g i
      · have hm : f m ≠ g m := fun hm ↦ h1 fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact h i hi
          · exact hm
        rw [if_pos h, if_neg hm, mul_zero]
      · rw [if_neg h, zero_mul]

/-! ## Layout of the lookup wires -/

/-- Distinctness of the lookup wires: address `y i` (`i < m`), AND chain `g j` (`1 ≤ j < m`),
table register `t i` (`i < k`). -/
structure LkLayout (y g t : ℕ → Wire n) (m k : ℕ) : Prop where
  yy : ∀ i j, i < m → j < m → i ≠ j → y i ≠ y j
  gg : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m → i ≠ j → g i ≠ g j
  tt : ∀ i j, i < k → j < k → i ≠ j → t i ≠ t j
  yg : ∀ i j, i < m → 1 ≤ j → j < m → y i ≠ g j
  yt : ∀ i j, i < m → j < k → y i ≠ t j
  gt : ∀ i j, 1 ≤ i → i < m → j < k → g i ≠ t j

/-- Running-AND wire: `y 0` at position `0`, chain ancilla `g j` after. -/
def rW (y g : ℕ → Wire n) (j : ℕ) : Wire n := if j = 0 then y 0 else g j

theorem rW_zero (y g : ℕ → Wire n) : rW y g 0 = y 0 := rfl

theorem rW_pos (y g : ℕ → Wire n) {j : ℕ} (hj : j ≠ 0) : rW y g j = g j := by
  simp [rW, hj]

section LayoutLemmas

variable {y g t : ℕ → Wire n} {m k : ℕ}

theorem rW_ne_t (L : LkLayout y g t m k) {i j : ℕ} (hi : i < m) (hj : j < k) : rW y g i ≠ t j := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [rW_zero]; exact L.yt 0 j hi hj
  · rw [rW_pos y g (by omega)]; exact L.gt i j hpos hi hj

theorem rW_ne_y (L : LkLayout y g t m k) {i j : ℕ} (hij : i < j) (hj : j < m) :
    rW y g i ≠ y j := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [rW_zero]; exact L.yy 0 j (by omega) hj (by omega)
  · rw [rW_pos y g (by omega)]; exact (L.yg j i hj hpos (by omega)).symm

theorem rW_ne_g (L : LkLayout y g t m k) {i j : ℕ} (hij : i < j) (hj : j < m) :
    rW y g i ≠ g j := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [rW_zero]; exact L.yg 0 j (by omega) (by omega) hj
  · rw [rW_pos y g (by omega)]; exact L.gg i j hpos (by omega) (by omega) hj (by omega)

end LayoutLemmas

/-! ## Address flips -/

/-- Flip `q` when bit `m` of `a` is `0`. -/
def flipStep (q : Wire n) (a m : ℕ) : RProg n := if a / 2 ^ m % 2 = 0 then .x q else .skip

/-- Flip the address bits `y i`, `i < m`, at the `0` bits of `a`. -/
def flip (y : ℕ → Wire n) (a : ℕ) : ℕ → RProg n
  | 0 => .skip
  | m + 1 => .seq (flip y a m) (flipStep (y m) a m)

theorem flipStep_perm (q : Wire n) (a m : ℕ) (β : BitAssignment n) :
    (flipStep q a m).perm β = Function.update β q (β q + 1 + bitZ a m) := by
  unfold flipStep
  split_ifs with h
  · have hb : bitZ a m = 0 := by rw [bitZ, h, Nat.cast_zero]
    rw [hb, add_zero]
    rfl
  · have h1 : a / 2 ^ m % 2 = 1 := by omega
    have hb : bitZ a m = 1 := by rw [bitZ, h1, Nat.cast_one]
    rw [hb, z2_aa, Function.update_eq_self]
    rfl

theorem flipStep_valid (q : Wire n) (a m : ℕ) (β : BitAssignment n) : (flipStep q a m).Valid β := by
  unfold flipStep
  split_ifs <;> trivial

theorem flipStep_nT (q : Wire n) (a m : ℕ) : (flipStep q a m).nT = 0 := by
  unfold flipStep
  split_ifs <;> rfl

theorem flip_nT (y : ℕ → Wire n) (a : ℕ) : ∀ m, (flip y a m).nT = 0
  | 0 => rfl
  | m + 1 => by simp only [flip, RProg.nT, flip_nT y a m, flipStep_nT]

theorem flip_spec (y : ℕ → Wire n) (a : ℕ) : ∀ m, (∀ i j, i < m → j < m → i ≠ j → y i ≠ y j) →
    ∀ β : BitAssignment n, (flip y a m).Valid β ∧
      (∀ i, i < m → (flip y a m).perm β (y i) = β (y i) + 1 + bitZ a i) ∧
      (∀ w, (∀ i, i < m → w ≠ y i) → (flip y a m).perm β w = β w)
  | 0 => fun _ β ↦ ⟨trivial, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | m + 1 => by
    intro hyy β
    obtain ⟨hV, hY, hW⟩ := flip_spec y a m (fun i j hi hj hij ↦ hyy i j (by omega) (by omega) hij) β
    have hcomp : (flip y a (m + 1)).perm β =
        Function.update ((flip y a m).perm β) (y m) ((flip y a m).perm β (y m) + 1 + bitZ a m) := by
      simp only [flip, RProg.perm, Equiv.trans_apply, flipStep_perm]
    have hym : (flip y a m).perm β (y m) = β (y m) :=
      hW _ fun i hi ↦ hyy m i (by omega) (by omega) (by omega)
    refine ⟨⟨hV, flipStep_valid _ _ _ _⟩, ?_, ?_⟩
    · intro i hi
      rw [hcomp]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne (hyy i m (by omega) (by omega) (by omega)), hY i hi]
      · rw [Function.update_self, hym]
    · intro w hw
      rw [hcomp, Function.update_of_ne (hw m (by omega)), hW w fun i hi ↦ hw i (by omega)]

/-! ## Fan-out of one flag into the table register -/

/-- CNOT `s → q` when bit `i` of `w` is `1`. -/
def fanStep (s q : Wire n) (w i : ℕ) : RProg n := if w / 2 ^ i % 2 = 0 then .skip else .cnot s q

/-- `t i ^= bit i of w · s` for `i < k`. -/
def fan (s : Wire n) (t : ℕ → Wire n) (w : ℕ) : ℕ → RProg n
  | 0 => .skip
  | k + 1 => .seq (fan s t w k) (fanStep s (t k) w k)

theorem fanStep_perm {s q : Wire n} (h : s ≠ q) (w i : ℕ) (β : BitAssignment n) :
    (fanStep s q w i).perm β = Function.update β q (β q + bitZ w i * β s) := by
  unfold fanStep
  split_ifs with hc
  · have hb : bitZ w i = 0 := by rw [bitZ, hc, Nat.cast_zero]
    rw [hb, zero_mul, add_zero, Function.update_eq_self]
    rfl
  · have h1 : w / 2 ^ i % 2 = 1 := by omega
    have hb : bitZ w i = 1 := by rw [bitZ, h1, Nat.cast_one]
    rw [hb, one_mul]
    exact cnotPerm_apply_of_ne h β

theorem fanStep_valid (s q : Wire n) (w i : ℕ) (β : BitAssignment n) : (fanStep s q w i).Valid β := by
  unfold fanStep
  split_ifs <;> trivial

theorem fanStep_nT (s q : Wire n) (w i : ℕ) : (fanStep s q w i).nT = 0 := by
  unfold fanStep
  split_ifs <;> rfl

theorem fan_nT (s : Wire n) (t : ℕ → Wire n) (w : ℕ) : ∀ k, (fan s t w k).nT = 0
  | 0 => rfl
  | k + 1 => by simp only [fan, RProg.nT, fan_nT s t w k, fanStep_nT]

theorem fan_spec (s : Wire n) (t : ℕ → Wire n) (w : ℕ) : ∀ k,
    (∀ i j, i < k → j < k → i ≠ j → t i ≠ t j) → (∀ i, i < k → s ≠ t i) →
    ∀ β : BitAssignment n, (fan s t w k).Valid β ∧
      (∀ i, i < k → (fan s t w k).perm β (t i) = β (t i) + bitZ w i * β s) ∧
      (∀ x, (∀ i, i < k → x ≠ t i) → (fan s t w k).perm β x = β x)
  | 0 => fun _ _ β ↦ ⟨trivial, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | k + 1 => by
    intro htt hst β
    obtain ⟨hV, hT, hF⟩ := fan_spec s t w k (fun i j hi hj hij ↦ htt i j (by omega) (by omega) hij)
      (fun i hi ↦ hst i (by omega)) β
    have hs : (fan s t w k).perm β s = β s := hF s fun i hi ↦ hst i (by omega)
    have htk : (fan s t w k).perm β (t k) = β (t k) :=
      hF _ fun i hi ↦ htt k i (by omega) (by omega) (by omega)
    have hcomp : (fan s t w (k + 1)).perm β =
        Function.update ((fan s t w k).perm β) (t k)
          ((fan s t w k).perm β (t k) + bitZ w k * (fan s t w k).perm β s) := by
      simp only [fan, RProg.perm, Equiv.trans_apply, fanStep_perm (hst k (by omega))]
    refine ⟨⟨hV, fanStep_valid _ _ _ _ _⟩, ?_, ?_⟩
    · intro i hi
      rw [hcomp]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne (htt i k (by omega) (by omega) (by omega)), hT i hi]
      · rw [Function.update_self, htk, hs]
    · intro x hx
      rw [hcomp, Function.update_of_ne (hx k (by omega)), hF x fun i hi ↦ hx i (by omega)]

/-! ## The AND chain -/

/-- `chain body l j`: compute `g j = rW (j-1) ∧ y j`, …, `g (j+l-1)` with `andC`, run `body`, and
uncompute in reverse order with the measurement-based `andU`. -/
def chain (y g : ℕ → Wire n) (body : RProg n) : ℕ → ℕ → RProg n
  | 0, _ => body
  | l + 1, j => .seq (.andC (rW y g (j - 1)) (y j) (g j))
      (.seq (chain y g body l (j + 1)) (.andU (rW y g (j - 1)) (y j) (g j)))

theorem chain_nT (y g : ℕ → Wire n) (body : RProg n) :
    ∀ l j, (chain y g body l j).nT ≤ 4 * l + body.nT
  | 0, _ => by simp [chain]
  | l + 1, j => by
    have h := chain_nT y g body l (j + 1)
    simp only [chain, RProg.nT]
    split_ifs <;> omega

theorem chain_spec {y g t : ℕ → Wire n} {m k : ℕ} (L : LkLayout y g t m k) (B : RProg n)
    (c : ℕ → ZMod 2)
    (hB : ∀ β : BitAssignment n, B.Valid β ∧
      (∀ i, i < k → B.perm β (t i) = β (t i) + c i * β (rW y g (m - 1))) ∧
      (∀ x, (∀ i, i < k → x ≠ t i) → B.perm β x = β x)) :
    ∀ l j, 1 ≤ j → j + l = m → ∀ β : BitAssignment n, (∀ i, j ≤ i → i < m → β (g i) = 0) →
      (chain y g B l j).Valid β ∧
      (∀ i, i < k → (chain y g B l j).perm β (t i) =
        β (t i) + c i * (β (rW y g (j - 1)) * ∏ i' ∈ Finset.Ico j m, β (y i'))) ∧
      (∀ x, (∀ i, i < k → x ≠ t i) → (chain y g B l j).perm β x = β x) := by
  intro l
  induction l with
  | zero =>
    intro j _ hjm β _
    have hj : j = m := by omega
    subst hj
    obtain ⟨hV, hT, hF⟩ := hB β
    refine ⟨hV, fun i hi ↦ ?_, hF⟩
    rw [Finset.Ico_self, Finset.prod_empty, mul_one]
    exact hT i hi
  | succ l ih =>
    intro j hj1 hjm β hcl
    have hjlt : j < m := by omega
    set p := rW y g (j - 1) with hp
    have hpq : p ≠ y j := rW_ne_y L (by omega) hjlt
    have hpa : p ≠ g j := rW_ne_g L (by omega) hjlt
    have hqa : y j ≠ g j := L.yg j j hjlt hj1 hjlt
    have hd : p ≠ y j ∧ p ≠ g j ∧ y j ≠ g j := ⟨hpq, hpa, hqa⟩
    have ha0 : β (g j) = 0 := hcl j le_rfl hjlt
    have hat : ∀ i, i < k → g j ≠ t i := fun i hi ↦ L.gt j i hj1 hjlt hi
    have hpt : ∀ i, i < k → p ≠ t i := fun i hi ↦ rW_ne_t L (by omega) hi
    have hqt : ∀ i, i < k → y j ≠ t i := fun i hi ↦ L.yt j i hjlt hi
    -- after the `andC`
    set β1 := toffPerm p (y j) (g j) β with hβ1
    have v1a : β1 (g j) = β p * β (y j) := by rw [hβ1, toff_at_a hd, ha0, zero_add]
    have v1w : ∀ x, x ≠ g j → β1 x = β x := fun x hx ↦ toff_at_ne hx β
    have hcl1 : ∀ i, j + 1 ≤ i → i < m → β1 (g i) = 0 := by
      intro i hi1 hi2
      rw [v1w _ (L.gg i j (by omega) hi2 hj1 hjlt (by omega))]
      exact hcl i (by omega) hi2
    obtain ⟨hV, hT, hF⟩ := ih (j + 1) (by omega) (by omega) β1 hcl1
    set β2 := (chain y g B l (j + 1)).perm β1 with hβ2
    have v2a : β2 (g j) = β p * β (y j) := by rw [hF _ hat, v1a]
    have v2p : β2 p = β p := by rw [hF _ hpt, v1w _ hpa]
    have v2q : β2 (y j) = β (y j) := by rw [hF _ hqt, v1w _ hqa]
    have hrj : rW y g (j + 1 - 1) = g j := by
      rw [show j + 1 - 1 = j by omega, rW_pos y g (by omega)]
    have hcomp : (chain y g B (l + 1) j).perm β = toffPerm p (y j) (g j) β2 := rfl
    have hvalid : (chain y g B (l + 1) j).Valid β ↔ β (g j) = 0 ∧
        (chain y g B l (j + 1)).Valid β1 ∧ (β2 (g j) = β2 p * β2 (y j)) := Iff.rfl
    refine ⟨hvalid.2 ⟨ha0, hV, by rw [v2a, v2p, v2q]⟩, ?_, ?_⟩
    · intro i hi
      rw [hcomp, toff_at_ne (hat i hi).symm, hT i hi, hrj, v1a, v1w _ (hat i hi).symm,
        Finset.prod_eq_prod_Ico_succ_bot hjlt]
      have hprod : ∏ i' ∈ Finset.Ico (j + 1) m, β1 (y i') = ∏ i' ∈ Finset.Ico (j + 1) m, β (y i') :=
        Finset.prod_congr rfl fun i' hi' ↦ by
          have := Finset.mem_Ico.mp hi'
          exact v1w _ (L.yg i' j this.2 hj1 hjlt)
      rw [hprod]
      ring
    · intro x hx
      rw [hcomp]
      by_cases hxa : x = g j
      · subst hxa
        rw [toff_at_a hd, v2a, v2p, v2q, CharTwo.add_self_eq_zero, ha0]
      · rw [toff_at_ne hxa, hF x hx, v1w x hxa]

/-! ## One lookup block (one address) -/

/-- Lookup block for address `a` and table word `w`: `t ^= (y = a ? w : 0)`. -/
def blk (y g t : ℕ → Wire n) (m k a w : ℕ) : RProg n :=
  .seq (flip y a m) (.seq (chain y g (fan (rW y g (m - 1)) t w k) (m - 1) 1) (flip y a m))

theorem blk_nT (y g t : ℕ → Wire n) (m k a w : ℕ) : (blk y g t m k a w).nT ≤ 4 * (m - 1) := by
  have h := chain_nT y g (fan (rW y g (m - 1)) t w k) (m - 1) 1
  simp only [blk, RProg.nT, flip_nT, fan_nT] at h ⊢
  omega

theorem blk_spec {y g t : ℕ → Wire n} {m k : ℕ} (L : LkLayout y g t m k) (hm : 1 ≤ m)
    (a w : ℕ) (ha : a < 2 ^ m) (β : BitAssignment n) (hcl : ∀ i, 1 ≤ i → i < m → β (g i) = 0) :
    (blk y g t m k a w).Valid β ∧
      (∀ i, i < k → (blk y g t m k a w).perm β (t i) =
        β (t i) + (if bval (fun j ↦ β (y j)) m = a then bitZ w i else 0)) ∧
      (∀ x, (∀ i, i < k → x ≠ t i) → (blk y g t m k a w).perm β x = β x) := by
  obtain ⟨hV1, hY1, hW1⟩ := flip_spec y a m L.yy β
  set β1 := (flip y a m).perm β with hβ1
  have hcl1 : ∀ i, 1 ≤ i → i < m → β1 (g i) = 0 := by
    intro i hi1 hi2
    rw [hW1 _ fun j hj ↦ (L.yg j i hj hi1 hi2).symm]
    exact hcl i hi1 hi2
  have hB := fan_spec (rW y g (m - 1)) t w k L.tt (fun i hi ↦ rW_ne_t L (by omega) hi)
  obtain ⟨hV2, hT2, hF2⟩ := chain_spec L _ (fun i ↦ bitZ w i) hB (m - 1) 1 le_rfl (by omega) β1
    (fun i hi1 hi2 ↦ hcl1 i hi1 hi2)
  set β2 := (chain y g (fan (rW y g (m - 1)) t w k) (m - 1) 1).perm β1 with hβ2
  obtain ⟨hV3, hY3, hW3⟩ := flip_spec y a m L.yy β2
  have hcomp : (blk y g t m k a w).perm β = (flip y a m).perm β2 := rfl
  -- the AND of the flipped address bits
  have hprod : β1 (rW y g (1 - 1)) * ∏ i' ∈ Finset.Ico 1 m, β1 (y i') =
      if bval (fun j ↦ β (y j)) m = a then 1 else 0 := by
    have e1 : ∏ i ∈ Finset.range m, β1 (y i) = β1 (y 0) * ∏ i ∈ Finset.Ico 1 m, β1 (y i) := by
      rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < m)]
    have e2 : ∏ i ∈ Finset.range m, β1 (y i) = ∏ i ∈ Finset.range m, (β (y i) + 1 + bitZ a i) :=
      Finset.prod_congr rfl fun i hi ↦ hY1 i (Finset.mem_range.mp hi)
    rw [show (1 : ℕ) - 1 = 0 from rfl, rW_zero, ← e1, e2, prod_match]
    by_cases h : bval (fun j ↦ β (y j)) m = a
    · rw [if_pos ((bval_eq_iff _ m a ha).1 h), if_pos h]
    · rw [if_neg (fun h' ↦ h ((bval_eq_iff _ m a ha).2 h')), if_neg h]
  refine ⟨⟨hV1, hV2, hV3⟩, ?_, ?_⟩
  · intro i hi
    have hyt : ∀ j, j < m → t i ≠ y j := fun j hj ↦ (L.yt j i hj hi).symm
    rw [hcomp, hW3 _ hyt, hT2 i hi, hprod, hW1 _ hyt]
    split_ifs <;> simp
  · intro x hx
    rw [hcomp]
    by_cases hxy : ∃ j, j < m ∧ x = y j
    · obtain ⟨j, hj, rfl⟩ := hxy
      rw [hY3 j hj, hF2 _ hx, hY1 j hj, z2_restore]
    · push_neg at hxy
      rw [hW3 x hxy, hF2 x hx, hW1 x hxy]

/-! ## The full lookup -/

/-- Run one lookup block per address in `as`. -/
def lookup (y g t : ℕ → Wire n) (m k : ℕ) (tab : ℕ → ℕ) : List ℕ → RProg n
  | [] => .skip
  | a :: as => .seq (blk y g t m k a (tab a)) (lookup y g t m k tab as)

theorem lookup_nT (y g t : ℕ → Wire n) (m k : ℕ) (tab : ℕ → ℕ) :
    ∀ as : List ℕ, (lookup y g t m k tab as).nT ≤ 4 * (m - 1) * as.length
  | [] => by simp [lookup, RProg.nT]
  | a :: as => by
    have h1 := blk_nT y g t m k a (tab a)
    have h2 := lookup_nT y g t m k tab as
    have e : 4 * (m - 1) * (as.length + 1) = 4 * (m - 1) * as.length + 4 * (m - 1) := by ring
    simp only [lookup, RProg.nT, List.length_cons]
    omega

theorem lookup_spec {y g t : ℕ → Wire n} {m k : ℕ} (L : LkLayout y g t m k) (hm : 1 ≤ m)
    (tab : ℕ → ℕ) : ∀ as : List ℕ, (∀ a ∈ as, a < 2 ^ m) →
    ∀ β : BitAssignment n, (∀ i, 1 ≤ i → i < m → β (g i) = 0) →
      (lookup y g t m k tab as).Valid β ∧
      (∀ i, i < k → (lookup y g t m k tab as).perm β (t i) = β (t i) +
        (as.map fun a ↦ if bval (fun j ↦ β (y j)) m = a then bitZ (tab a) i else 0).sum) ∧
      (∀ x, (∀ i, i < k → x ≠ t i) → (lookup y g t m k tab as).perm β x = β x)
  | [] => fun _ β _ ↦ ⟨trivial, fun i _ ↦ by simp [lookup, RProg.perm], fun _ _ ↦ rfl⟩
  | a :: as => by
    intro has β hcl
    obtain ⟨hV1, hT1, hF1⟩ := blk_spec L hm a (tab a) (has a (by simp)) β hcl
    set β1 := (blk y g t m k a (tab a)).perm β with hβ1
    have hcl1 : ∀ i, 1 ≤ i → i < m → β1 (g i) = 0 := by
      intro i hi1 hi2
      rw [hF1 _ fun j hj ↦ L.gt i j hi1 hi2 hj]
      exact hcl i hi1 hi2
    have hY : bval (fun j ↦ β1 (y j)) m = bval (fun j ↦ β (y j)) m :=
      bval_congr fun j hj ↦ hF1 _ fun i hi ↦ L.yt j i hj hi
    obtain ⟨hV2, hT2, hF2⟩ := lookup_spec L hm tab as (fun b hb ↦ has b (by simp [hb])) β1 hcl1
    refine ⟨⟨hV1, hV2⟩, ?_, ?_⟩
    · intro i hi
      show (lookup y g t m k tab as).perm β1 (t i) = _
      rw [hT2 i hi, hY, hT1 i hi, List.map_cons, List.sum_cons, add_assoc]
    · intro x hx
      show (lookup y g t m k tab as).perm β1 x = _
      rw [hF2 x hx, hF1 x hx]

theorem sum_ind_nodup (F : ℕ → ZMod 2) (Y : ℕ) : ∀ as : List ℕ, as.Nodup →
    (as.map fun a ↦ if Y = a then F a else 0).sum = if Y ∈ as then F Y else 0
  | [] => fun _ ↦ by simp
  | a :: as => by
    intro hnd
    rw [List.nodup_cons] at hnd
    have ih := sum_ind_nodup F Y as hnd.2
    rw [List.map_cons, List.sum_cons, ih]
    by_cases hY : Y = a
    · subst hY
      simp [hnd.1]
    · simp [hY]

/-- Addresses with a nonzero table entry. -/
def addrs (tab : ℕ → ℕ) (m : ℕ) : List ℕ := (List.range (2 ^ m)).filter fun a ↦ tab a ≠ 0

theorem addrs_nodup (tab : ℕ → ℕ) (m : ℕ) : (addrs tab m).Nodup :=
  List.Nodup.filter _ (List.nodup_range ..)

theorem addrs_lt (tab : ℕ → ℕ) (m : ℕ) : ∀ a ∈ addrs tab m, a < 2 ^ m := by
  intro a ha
  simp only [addrs, List.mem_filter, List.mem_range] at ha
  exact ha.1

theorem addrs_sum (tab : ℕ → ℕ) (m : ℕ) (Y : ℕ) (hY : Y < 2 ^ m) (i : ℕ) :
    ((addrs tab m).map fun a ↦ if Y = a then bitZ (tab a) i else 0).sum = bitZ (tab Y) i := by
  rw [sum_ind_nodup _ Y _ (addrs_nodup tab m)]
  by_cases h : tab Y = 0
  · rw [h, bitZ_zero_left]
    split_ifs <;> rfl
  · have : Y ∈ addrs tab m := by
      simp only [addrs, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hY, h⟩
    rw [if_pos this]

/-! ## Lookup, add, lookup -/

/-- `t ^= z(y); b += t; t ^= z(y)`. -/
def tprog (y g t b : ℕ → Wire n) (k : ℕ) (tab : ℕ → ℕ) : RProg n :=
  .seq (lookup y g t k k tab (addrs tab k))
    (.seq (adder t b g k) (lookup y g t k k tab (addrs tab k)))

theorem tprog_nT (y g t b : ℕ → Wire n) (k : ℕ) (tab : ℕ → ℕ) :
    (tprog y g t b k tab).nT ≤ 8 * (k - 1) * (addrs tab k).length + 4 * (k - 1) := by
  have h1 := lookup_nT y g t k k tab (addrs tab k)
  have h2 := adder_nT_le t b g k
  have h3 : 8 * (k - 1) * (addrs tab k).length = 2 * (4 * (k - 1) * (addrs tab k).length) := by
    ring
  simp only [tprog, RProg.nT]
  omega

theorem tprog_spec {y g t b : ℕ → Wire n} {k : ℕ} (LL : LkLayout y g t k k) (LA : Layout t b g k)
    (hyb : ∀ i j, i < k → j < k → y i ≠ b j) (hk : 1 ≤ k) (tab : ℕ → ℕ)
    (htab : ∀ a, tab a < 2 ^ k) (β : BitAssignment n)
    (ht0 : ∀ i, i < k → β (t i) = 0) (hg0 : ∀ i, 1 ≤ i → i < k → β (g i) = 0) :
    (tprog y g t b k tab).Valid β ∧
      bval (fun j ↦ (tprog y g t b k tab).perm β (b j)) k =
        (bval (fun j ↦ β (b j)) k + tab (bval (fun j ↦ β (y j)) k)) % 2 ^ k ∧
      (∀ x, (∀ j, j < k → x ≠ b j) → (tprog y g t b k tab).perm β x = β x) := by
  set Y := bval (fun j ↦ β (y j)) k with hYdef
  have hYlt : Y < 2 ^ k := bval_lt _ _
  -- first lookup
  obtain ⟨hV1, hT1, hF1⟩ := lookup_spec LL hk tab (addrs tab k) (addrs_lt tab k) β hg0
  set β1 := (lookup y g t k k tab (addrs tab k)).perm β with hβ1
  have v1t : ∀ i, i < k → β1 (t i) = bitZ (tab Y) i := by
    intro i hi
    rw [hT1 i hi, ht0 i hi, zero_add, ← hYdef, addrs_sum tab k Y hYlt i]
  have hbt : ∀ j, j < k → ∀ i, i < k → b j ≠ t i := fun j hj i hi ↦ (LA.at_ i j hi hj).symm
  have hgt : ∀ j, 1 ≤ j → j < k → ∀ i, i < k → g j ≠ t i := fun j h1 h2 i hi ↦ LL.gt j i h1 h2 hi
  have v1b : ∀ j, j < k → β1 (b j) = β (b j) := fun j hj ↦ hF1 _ (hbt j hj)
  have hg1 : ∀ j, 1 ≤ j → j < k → β1 (g j) = 0 := fun j h1 h2 ↦ by
    rw [hF1 _ (hgt j h1 h2)]; exact hg0 j h1 h2
  -- the adder `b += t`
  obtain ⟨hV2, hF2, hB2⟩ := adder_spec LA hk β1 hg1
  set β2 := (adder t b g k).perm β1 with hβ2
  have hg2 : ∀ j, 1 ≤ j → j < k → β2 (g j) = 0 := fun j h1 h2 ↦ by
    rw [hF2 _ fun i hi ↦ (LA.tc i j hi h1 h2).symm]; exact hg1 j h1 h2
  have v2t : ∀ i, i < k → β2 (t i) = β1 (t i) := fun i hi ↦
    hF2 _ fun j hj ↦ LA.at_ i j hi hj
  have hY2 : bval (fun j ↦ β2 (y j)) k = Y := by
    refine bval_congr fun j hj ↦ ?_
    rw [hF2 _ fun i hi ↦ hyb j i hj hi, hF1 _ fun i hi ↦ LL.yt j i hj hi]
  -- second lookup
  obtain ⟨hV3, hT3, hF3⟩ := lookup_spec LL hk tab (addrs tab k) (addrs_lt tab k) β2 hg2
  have hcomp : (tprog y g t b k tab).perm β = (lookup y g t k k tab (addrs tab k)).perm β2 := rfl
  refine ⟨⟨hV1, hV2, hV3⟩, ?_, ?_⟩
  · rw [hcomp]
    have e1 : bval (fun j ↦ (lookup y g t k k tab (addrs tab k)).perm β2 (b j)) k =
        bval (fun j ↦ β2 (b j)) k := bval_congr fun j hj ↦ hF3 _ (hbt j hj)
    have e2 : bval (fun j ↦ β1 (t j)) k = tab Y := by
      rw [bval_congr v1t, bval_bitZ, Nat.mod_eq_of_lt (htab Y)]
    rw [e1, hB2, bval_congr v1b, e2]
  · intro x hx
    rw [hcomp]
    by_cases hxt : ∃ i, i < k ∧ x = t i
    · obtain ⟨i, hi, rfl⟩ := hxt
      rw [hT3 i hi, hY2, addrs_sum tab k Y hYlt i, v2t i hi, v1t i hi, CharTwo.add_self_eq_zero,
        ht0 i hi]
    · push_neg at hxt
      rw [hF3 x hxt, hF2 x hx, hF1 x hxt]

/-! ## Placement on the arcsin-spec registers -/

/-- Table register `t i`: ancilla positions `0, …, k-1`. -/
def tLk {k : ℕ} (rAnc : QRegister (2 * k - 1) n) (hk : 0 < k) (i : ℕ) : Wire n :=
  rAnc ⟨i % (2 * k - 1), Nat.mod_lt _ (by omega)⟩

/-- AND chain / carry `g j` (`1 ≤ j < k`): ancilla positions `k, …, 2k-2`. -/
def gLk {k : ℕ} (rAnc : QRegister (2 * k - 1) n) (hk : 0 < k) (j : ℕ) : Wire n :=
  rAnc ⟨(k + j - 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩

/-- The table as a function on naturals (`0` outside `Fin (2^k)`). -/
def tableTab (k : ℕ) (z : Fin (2 ^ k) → Fin (2 ^ k)) (a : ℕ) : ℕ :=
  if h : a < 2 ^ k then (z ⟨a, h⟩).val else 0

theorem tableTab_lt (k : ℕ) (z : Fin (2 ^ k) → Fin (2 ^ k)) (a : ℕ) : tableTab k z a < 2 ^ k := by
  unfold tableTab
  split_ifs
  · exact (z _).isLt
  · positivity

/-- The program on the arcsin-spec registers (data = `k` wires of `b`, then `k` wires of `y`;
ancillas = `2k - 1`). Degenerate gates compile to the identity, so no disjointness is needed. -/
def tableProgram {Var : Type} (v : Var) (k : ℕ) (z : Fin (2 ^ k) → Fin (2 ^ k))
    (rData : QRegister (2 * k) n) (rAnc : QRegister (2 * k - 1) n) : DynamicCircuit Var n :=
  if hk : 0 < k then
    (tprog (aW rData hk) (gLk rAnc hk) (tLk rAnc hk) (tW rData hk) k (tableTab k z)).toDyn v
  else .identity

theorem table_layouts {k : ℕ} (rData : QRegister (2 * k) n) (rAnc : QRegister (2 * k - 1) n)
    (hdisj : rData.DisjointWires rAnc) (hk : 0 < k) :
    LkLayout (aW rData hk) (gLk rAnc hk) (tLk rAnc hk) k k ∧
      Layout (tLk rAnc hk) (tW rData hk) (gLk rAnc hk) k ∧
      (∀ i j, i < k → j < k → aW rData hk i ≠ tW rData hk j) := by
  have hD : ∀ x y, rData x = rData y → x = y := fun x y h ↦ rData.wires.injective h
  have hA : ∀ x y, rAnc x = rAnc y → x = y := fun x y h ↦ rAnc.wires.injective h
  have hX : ∀ x y, rData x ≠ rAnc y := QRegister.disjoint_iff.mp hdisj
  -- index facts
  have iy : ∀ i j, i < k → j < k → aW rData hk i = aW rData hk j → i = j := by
    intro i j hi hj heq
    have := congrArg Fin.val (hD _ _ heq)
    simp only [Nat.mod_eq_of_lt (show k + i < 2 * k by omega),
      Nat.mod_eq_of_lt (show k + j < 2 * k by omega)] at this
    omega
  have ib : ∀ i j, i < k → j < k → tW rData hk i = tW rData hk j → i = j := by
    intro i j hi hj heq
    have := congrArg Fin.val (hD _ _ heq)
    simp only [Nat.mod_eq_of_lt (show i < 2 * k by omega),
      Nat.mod_eq_of_lt (show j < 2 * k by omega)] at this
    omega
  have iyb : ∀ i j, i < k → j < k → aW rData hk i ≠ tW rData hk j := by
    intro i j hi hj heq
    have := congrArg Fin.val (hD _ _ heq)
    simp only [Nat.mod_eq_of_lt (show k + i < 2 * k by omega),
      Nat.mod_eq_of_lt (show j < 2 * k by omega)] at this
    omega
  have it : ∀ i j, i < k → j < k → tLk rAnc hk i = tLk rAnc hk j → i = j := by
    intro i j hi hj heq
    have := congrArg Fin.val (hA _ _ heq)
    simp only [Nat.mod_eq_of_lt (show i < 2 * k - 1 by omega),
      Nat.mod_eq_of_lt (show j < 2 * k - 1 by omega)] at this
    omega
  have ig : ∀ i j, 1 ≤ i → i < k → 1 ≤ j → j < k → gLk rAnc hk i = gLk rAnc hk j → i = j := by
    intro i j _ hi _ hj heq
    have := congrArg Fin.val (hA _ _ heq)
    simp only [Nat.mod_eq_of_lt (show k + i - 1 < 2 * k - 1 by omega),
      Nat.mod_eq_of_lt (show k + j - 1 < 2 * k - 1 by omega)] at this
    omega
  have igt : ∀ i j, 1 ≤ i → i < k → j < k → gLk rAnc hk i ≠ tLk rAnc hk j := by
    intro i j _ hi hj heq
    have := congrArg Fin.val (hA _ _ heq)
    simp only [Nat.mod_eq_of_lt (show k + i - 1 < 2 * k - 1 by omega),
      Nat.mod_eq_of_lt (show j < 2 * k - 1 by omega)] at this
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, iyb⟩
  · exact fun i j hi hj hij heq ↦ hij (iy i j hi hj heq)
  · exact fun i j h1 hi h2 hj hij heq ↦ hij (ig i j h1 hi h2 hj heq)
  · exact fun i j hi hj hij heq ↦ hij (it i j hi hj heq)
  · exact fun i j _ _ _ heq ↦ hX _ _ heq
  · exact fun i j _ _ heq ↦ hX _ _ heq
  · exact igt
  · exact fun i j _ _ heq ↦ hX _ _ heq.symm
  · exact fun i j hi h1 hj heq ↦ igt j i h1 hj hi heq.symm
  · exact fun i j _ _ _ heq ↦ hX _ _ heq
  · exact fun i j hi hj hij heq ↦ hij (it i j hi hj heq)
  · exact fun i j hi hj hij heq ↦ hij (ib i j hi hj heq)
  · exact fun i j h1 hi h2 hj hij heq ↦ hij (ig i j h1 hi h2 hj heq)

/-! ## Basis-index arithmetic for a general table -/

theorem equalTableAddPerm_val (k : ℕ) (z : Fin (2 ^ k) → Fin (2 ^ k)) (E : Fin (2 ^ (2 * k)))
    (y : Fin (2 ^ k)) (hy : y.val = E.val / 2 ^ k) :
    ((equalTableAddPerm z) E).val = (E.val % 2 ^ k + (z y).val) % 2 ^ k + 2 ^ k * (E.val / 2 ^ k) := by
  have hlt : E.val / 2 ^ k < 2 ^ k :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact E.isLt)
  have hy' : y = ⟨E.val / 2 ^ k, hlt⟩ := Fin.ext hy
  subst hy'
  simp [equalTableAddPerm, splitEqualBasisEquiv, splitBasisEquiv, addRightShear,
    finProdFinEquiv_apply_val, Fin.val_add, Fin.coe_divNat, Fin.coe_modNat]
  all_goals rfl

theorem table_index {k : ℕ} (rData : QRegister (2 * k) n) (hk : 0 < k)
    (z : Fin (2 ^ k) → Fin (2 ^ k)) (out β : BitAssignment n)
    (hB : bval (fun j ↦ out (tW rData hk j)) k =
      (bval (fun j ↦ β (tW rData hk j)) k + tableTab k z (bval (fun j ↦ β (aW rData hk j)) k)) %
        2 ^ k)
    (hay : ∀ j, j < k → out (aW rData hk j) = β (aW rData hk j)) :
    (basisBits (2 * k)).symm (fun i ↦ out (rData i)) =
      (equalTableAddPerm z) ((basisBits (2 * k)).symm (fun i ↦ β (rData i))) := by
  have hEv := data_val rData hk β
  have hBlt := bval_lt (fun j ↦ β (tW rData hk j)) k
  have hYlt := bval_lt (fun j ↦ β (aW rData hk j)) k
  have hpow : 0 < 2 ^ k := by positivity
  have hmod : ((basisBits (2 * k)).symm (fun i ↦ β (rData i))).val % 2 ^ k =
      bval (fun j ↦ β (tW rData hk j)) k := by
    rw [hEv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBlt]
  have hdiv : ((basisBits (2 * k)).symm (fun i ↦ β (rData i))).val / 2 ^ k =
      bval (fun j ↦ β (aW rData hk j)) k := by
    rw [hEv, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hBlt, zero_add]
  apply Fin.ext
  rw [equalTableAddPerm_val k z _ ⟨_, hYlt⟩ hdiv.symm, data_val rData hk out, hB,
    bval_congr hay, hmod, hdiv]
  simp [tableTab, hYlt]

/-! ## Main theorems -/

section Main

variable {Var : Type} [DecidableEq Var]

/-- **Table-addition theorem.** For every width `k ≥ 1`, every table `z`, and every disjoint
placement, `tableProgram v k z` realizes `|y⟩|b⟩ ↦ |y⟩|(b + z(y)) mod 2^k⟩`
(= `arcsinTableUnitary z`) as a clean subroutine with `2k - 1` ancillas. -/
theorem table_realizes (v : Var) {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ k) → Fin (2 ^ k))
    (rData : QRegister (2 * k) n) (rAnc : QRegister (2 * k - 1) n)
    (hdisj : rData.DisjointWires rAnc) :
    RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary z)
      (tableProgram v k z rData rAnc).compile := by
  have hk0 : 0 < k := hk
  obtain ⟨LL, LA, hyb⟩ := table_layouts rData rAnc hdisj hk0
  set y := aW rData hk0
  set g := gLk rAnc hk0
  set t := tLk rAnc hk0
  set b := tW rData hk0
  set P := tprog y g t b k (tableTab k z)
  have hprog : tableProgram v k z rData rAnc = P.toDyn v := by
    simp only [tableProgram, dif_pos hk0]
    rfl
  rw [hprog]
  let σ : Equiv.Perm (Fin (2 ^ (2 * k))) := equalTableAddPerm z
  let h : Equiv.Perm (BitAssignment n) := (basisBits n).permCongr (liftPerm rData σ)
  have hU : rData.embedUnitary (arcsinTableUnitary z) = gU h := by
    rw [arcsinTableUnitary, embedUnitary_permutationUnitary, gU]
    congr 1
    ext x
    simp [h, Equiv.permCongr_apply]
    rfl
  have hclean_t : ∀ β, Clean rAnc β → ∀ i, i < k → β (t i) = 0 := fun β hβ i _ ↦ hβ _
  have hclean_g : ∀ β, Clean rAnc β → ∀ j, 1 ≤ j → j < k → β (g j) = 0 :=
    fun β hβ j _ _ ↦ hβ _
  have hspec := fun β (hβ : Clean rAnc β) ↦
    tprog_spec LL LA hyb hk (tableTab k z) (tableTab_lt k z) β (hclean_t β hβ) (hclean_g β hβ)
  have hS : SoundF v (P.toDyn v) (Clean rAnc) P.perm :=
    sound_weaken (RProg.sound v _) fun β hβ ↦ (hspec β hβ).1
  have hh_apply : ∀ β, h β = basisBits n (rData.replaceIndex ((basisBits n).symm β)
      (σ (rData.extractIndex ((basisBits n).symm β)))) := by
    intro β
    simp only [h, Equiv.permCongr_apply, liftPerm_apply]
  have hh_out : ∀ β w, w ∉ Set.range rData.wires → h β w = β w := by
    intro β w hw
    rw [hh_apply, QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hw, Equiv.apply_symm_apply]
  have hh_in : ∀ β (i : Fin (2 * k)),
      h β (rData i) = basisBits (2 * k) (σ (rData.extractIndex ((basisBits n).symm β))) i := by
    intro β i
    rw [hh_apply, QRegister.basisBits_replaceIndex_apply]
  have hext : ∀ β, rData.extractIndex ((basisBits n).symm β) =
      (basisBits (2 * k)).symm (fun i ↦ β (rData i)) := by
    intro β
    simp [QRegister.extractIndex]
  have hgh : ∀ β, Clean rAnc β → P.perm β = h β := by
    intro β hβ
    obtain ⟨_, hB, hF⟩ := hspec β hβ
    have hb_range : ∀ w, w ∉ Set.range rData.wires → ∀ j, j < k → w ≠ b j := by
      intro w hw j _ heq
      exact hw ⟨_, heq.symm⟩
    have hay : ∀ j, j < k → P.perm β (y j) = β (y j) := by
      intro j hj
      exact hF _ fun j' hj' ↦ hyb j j' hj hj'
    have hdata : (basisBits (2 * k)).symm (fun i ↦ P.perm β (rData i)) =
        σ (rData.extractIndex ((basisBits n).symm β)) := by
      rw [hext]
      exact table_index rData hk0 z _ β hB hay
    funext w
    by_cases hw : w ∈ Set.range rData.wires
    · obtain ⟨i, rfl⟩ := hw
      rw [hh_in, ← hdata, Equiv.apply_symm_apply]
    · rw [hh_out β w hw, hF w (hb_range w hw)]
  have hh : ∀ β, Clean rAnc β → Clean rAnc (h β) := by
    intro β hβ j
    rw [hh_out β _ (fun hm ↦ ?_)]
    · exact hβ j
    · obtain ⟨i, hi⟩ := hm
      exact QRegister.disjoint_iff.mp hdisj i j hi
  exact realizes_of_sound v rData rAnc hdisj _ _ _ h hU hS hgh hh

/-- **Resource bound** on every placement: `T ≤ 8 (k-1) · #addresses + 4 (k-1)`, no `TOFF`. -/
theorem table_counts_le (v : Var) (k : ℕ) (z : Fin (2 ^ k) → Fin (2 ^ k))
    (rData : QRegister (2 * k) n) (rAnc : QRegister (2 * k - 1) n) :
    (tableProgram v k z rData rAnc).count PrimitiveGate.T ≤
        8 * (k - 1) * (addrs (tableTab k z) k).length + 4 * (k - 1) ∧
      (tableProgram v k z rData rAnc).count PrimitiveGate.TOFF = 0 := by
  by_cases hk0 : 0 < k
  · simp only [tableProgram, dif_pos hk0]
    exact ⟨(RProg.count_T v _).trans_le (tprog_nT _ _ _ _ k _), RProg.count_TOFF v _⟩
  · simp only [tableProgram, dif_neg hk0]
    simp

end Main

end A5Q.Lk
