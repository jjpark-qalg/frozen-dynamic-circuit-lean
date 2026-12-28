/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Soundness of the hybrid simulator (`Hyb.lean`) against the array simulator
`G5P1Spec.SimSt.step`.

`Inv u bv M h s`: the hybrid state `h` describes the simulator state `s` for the key `u`
(truth-table index) and the values `bv` of the 25 input atoms: there is a valuation `V` of the
atoms, consistent with the product table, such that every wire bit, written flag and residual of `s`
is the value of the corresponding form, and `s.ok = true`. `hstep_sound`, `hrun_sound`,
`hruns_sound`: a successful hybrid run preserves `Inv` along `List.foldl SimSt.step`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Hyb

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof

/-! ## Tries -/

theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h
theorem ble_f {a b : ℕ} (h : ¬a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem get0_set0 (t : T0) (i j : ℕ) (x : Form) (hi : i < 1) (hj : j < 1) :
    get0 (set0 t i x) j = if j = i then x else get0 t j := by
  unfold get0 set0
  rw [if_pos (by omega)]

theorem get1_set1 (t : T1) (i j : ℕ) (x : Form) (hi : i < 2) (hj : j < 2) :
    get1 (set1 t i x) j = if j = i then x else get1 t j := by
  unfold get1 set1
  by_cases h1 : 1 ≤ i <;> by_cases h2 : 1 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get0_set0 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get0_set0 _ _ _ _ (by omega) (by omega)]

theorem get2_set2 (t : T2) (i j : ℕ) (x : Form) (hi : i < 4) (hj : j < 4) :
    get2 (set2 t i x) j = if j = i then x else get2 t j := by
  unfold get2 set2
  by_cases h1 : 2 ≤ i <;> by_cases h2 : 2 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get1_set1 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get1_set1 _ _ _ _ (by omega) (by omega)]

theorem get3_set3 (t : T3) (i j : ℕ) (x : Form) (hi : i < 8) (hj : j < 8) :
    get3 (set3 t i x) j = if j = i then x else get3 t j := by
  unfold get3 set3
  by_cases h1 : 4 ≤ i <;> by_cases h2 : 4 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get2_set2 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get2_set2 _ _ _ _ (by omega) (by omega)]

theorem get4_set4 (t : T4) (i j : ℕ) (x : Form) (hi : i < 16) (hj : j < 16) :
    get4 (set4 t i x) j = if j = i then x else get4 t j := by
  unfold get4 set4
  by_cases h1 : 8 ≤ i <;> by_cases h2 : 8 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get3_set3 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get3_set3 _ _ _ _ (by omega) (by omega)]

theorem get5_set5 (t : T5) (i j : ℕ) (x : Form) (hi : i < 32) (hj : j < 32) :
    get5 (set5 t i x) j = if j = i then x else get5 t j := by
  unfold get5 set5
  by_cases h1 : 16 ≤ i <;> by_cases h2 : 16 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get4_set4 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get4_set4 _ _ _ _ (by omega) (by omega)]

theorem get6_set6 (t : T6) (i j : ℕ) (x : Form) (hi : i < 64) (hj : j < 64) :
    get6 (set6 t i x) j = if j = i then x else get6 t j := by
  unfold get6 set6
  by_cases h1 : 32 ≤ i <;> by_cases h2 : 32 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get5_set5 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get5_set5 _ _ _ _ (by omega) (by omega)]

theorem get7_set7 (t : T7) (i j : ℕ) (x : Form) (hi : i < 128) (hj : j < 128) :
    get7 (set7 t i x) j = if j = i then x else get7 t j := by
  unfold get7 set7
  by_cases h1 : 64 ≤ i <;> by_cases h2 : 64 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get6_set6 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get6_set6 _ _ _ _ (by omega) (by omega)]

theorem get8_set8 (t : T8) (i j : ℕ) (x : Form) (hi : i < 256) (hj : j < 256) :
    get8 (set8 t i x) j = if j = i then x else get8 t j := by
  unfold get8 set8
  by_cases h1 : 128 ≤ i <;> by_cases h2 : 128 ≤ j
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true]
    rw [get7_set7 _ _ _ _ (by omega) (by omega)]
    by_cases e : j = i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega)]
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [if_neg (by omega)]
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false]
    rw [get7_set7 _ _ _ _ (by omega) (by omega)]

/-! ## Values -/

/-- bit `u` of a truth table, in `ZMod 2` -/
def tbit (t u : ℕ) : ZMod 2 := if t.testBit u then 1 else 0

/-- sum of the atoms `j < n` in the mask `s` -/
def sev (V : ℕ → ZMod 2) (s : ℕ) : ℕ → ZMod 2
  | 0 => 0
  | n + 1 => sev V s n + (if s.testBit n then V n else 0)

/-- value of a form for the key `u`, the atom valuation `V` and `n` atoms -/
def evF (u : ℕ) (V : ℕ → ZMod 2) (n : ℕ) (f : Form) : ZMod 2 := tbit f.1 u + sev V f.2 n

theorem zz (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem tbit_xor (a b u : ℕ) : tbit (a ^^^ b) u = tbit a u + tbit b u := by
  unfold tbit
  rw [Nat.testBit_xor]
  cases a.testBit u <;> cases b.testBit u <;> decide

theorem tbit_and (a b u : ℕ) : tbit (a &&& b) u = tbit a u * tbit b u := by
  unfold tbit
  rw [Nat.testBit_and]
  cases a.testBit u <;> cases b.testBit u <;> decide

theorem tbit_zero (u : ℕ) : tbit 0 u = 0 := by
  unfold tbit
  rw [Nat.zero_testBit]
  rfl

theorem sev_zero (V : ℕ → ZMod 2) : ∀ n, sev V 0 n = 0
  | 0 => rfl
  | n + 1 => by rw [sev, sev_zero V n, Nat.zero_testBit]; simp

theorem sev_xor (V : ℕ → ZMod 2) (a b : ℕ) : ∀ n, sev V (a ^^^ b) n = sev V a n + sev V b n
  | 0 => by simp [sev]
  | n + 1 => by
      rw [sev, sev, sev, sev_xor V a b n, Nat.testBit_xor]
      cases a.testBit n <;> cases b.testBit n
      · simp
      · simp only [Bool.false_bne, if_true, Bool.false_eq_true, if_false, add_zero]; ring
      · simp only [Bool.bne_false, if_true, Bool.false_eq_true, if_false, add_zero]; ring
      · simp only [bne_self_eq_false, Bool.false_eq_true, if_false, if_true, add_zero]
        linear_combination -zz (V n)

theorem sev_lt (V : ℕ → ZMod 2) {s n : ℕ} (h : s < 2 ^ n) : sev V s (n + 1) = sev V s n := by
  rw [sev, Nat.testBit_lt_two_pow h]
  simp

theorem sev_mono (V : ℕ → ZMod 2) {s n : ℕ} (h : s < 2 ^ n) : ∀ m, n ≤ m → sev V s m = sev V s n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [sev_lt V (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hm)), ih]

theorem sev_congr {V V' : ℕ → ZMod 2} (s : ℕ) : ∀ n, (∀ j < n, V' j = V j) → sev V' s n = sev V s n
  | 0, _ => rfl
  | n + 1, h => by
      rw [sev, sev, sev_congr s n (fun j hj ↦ h j (by omega)), h n (by omega)]

theorem sev_pow (V : ℕ → ZMod 2) (j : ℕ) : ∀ n, sev V (2 ^ j) n = if j < n then V j else 0
  | 0 => by simp [sev]
  | n + 1 => by
      rw [sev, sev_pow V j n, Nat.testBit_two_pow]
      by_cases h1 : j < n
      · have : ¬j = n := by omega
        simp [h1, this, show j < n + 1 by omega]
      · by_cases h2 : j = n
        · subst h2; simp
        · simp [h1, h2, show ¬j < n + 1 by omega]

theorem evF_xor (u : ℕ) (V : ℕ → ZMod 2) (n : ℕ) (f g : Form) :
    evF u V n (fxor f g) = evF u V n f + evF u V n g := by
  simp only [evF, fxor, tbit_xor, sev_xor]
  ring

theorem evF_fz (u : ℕ) (V : ℕ → ZMod 2) (n : ℕ) : evF u V n fz = 0 := by
  simp [evF, fz, tbit_zero, sev_zero]

theorem fisz_eq {f : Form} (h : fisz f = true) : f = fz := by
  simp only [fisz, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1 h.2

theorem evF_mono (u : ℕ) (V : ℕ → ZMod 2) {f : Form} {n m : ℕ} (h : f.2 < 2 ^ n) (hm : n ≤ m) :
    evF u V m f = evF u V n f := by
  simp only [evF, sev_mono V h m hm]

theorem evF_congr (u : ℕ) {V V' : ℕ → ZMod 2} (n : ℕ) (f : Form) (h : ∀ j < n, V' j = V j) :
    evF u V' n f = evF u V n f := by
  simp only [evF, sev_congr f.2 n h]

/-! ## The product table -/

/-- consistency of a valuation with the product table (newest first), with well-formedness -/
def VS (u : ℕ) (V : ℕ → ZMod 2) : List (Form × Form) → Prop
  | [] => True
  | d :: T =>
      (V (25 + T.length) = evF u V (25 + T.length) d.1 * evF u V (25 + T.length) d.2 ∧
        d.1.2 < 2 ^ (25 + T.length) ∧ d.2.2 < 2 ^ (25 + T.length)) ∧ VS u V T

theorem VS_congr (u : ℕ) {V V' : ℕ → ZMod 2} : ∀ T : List (Form × Form),
    (∀ j < 25 + T.length, V' j = V j) → VS u V T → VS u V' T
  | [], _, _ => trivial
  | d :: T, h, hv => by
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hv
      have hl : ∀ j < 25 + T.length, V' j = V j := fun j hj ↦ h j (by simp; omega)
      refine ⟨⟨?_, h2, h3⟩, VS_congr u T hl h4⟩
      rw [h (25 + T.length) (by simp), evF_congr u _ _ hl, evF_congr u _ _ hl, h1]

theorem look_spec (u : ℕ) (V : ℕ → ZMod 2) : ∀ (T : List (Form × Form)) (j : ℕ) (d : Form × Form),
    VS u V T → look T j = some d →
      j < T.length ∧ V (25 + j) = evF u V (25 + j) d.1 * evF u V (25 + j) d.2 ∧
        d.1.2 < 2 ^ (25 + j) ∧ d.2.2 < 2 ^ (25 + j)
  | [], _, _, _, h => by simp [look] at h
  | d' :: T, j, d, hv, h => by
      simp only [look] at h
      split_ifs at h with hj
      · simp only [Option.some.injEq] at h
        subst h
        subst hj
        exact ⟨by simp, hv.1⟩
      · obtain ⟨h1, h2⟩ := look_spec u V T j d hv.2 h
        exact ⟨by simp; omega, h2⟩

theorem hmul_spec (u : ℕ) (V : ℕ → ZMod 2) (h : HS) (fa fb : Form) (hVS : VS u V h.T)
    (hfa : fa.2 < 2 ^ (25 + h.T.length)) (hfb : fb.2 < 2 ^ (25 + h.T.length)) :
    ∃ V' : ℕ → ZMod 2, (∀ j < 25 + h.T.length, V' j = V j) ∧ VS u V' (hmul h fa fb).2 ∧
      25 + h.T.length ≤ 25 + (hmul h fa fb).2.length ∧
      (∀ f : Form, f.2 < 2 ^ (25 + h.T.length) →
        evF u V' (25 + (hmul h fa fb).2.length) f = evF u V (25 + h.T.length) f) ∧
      evF u V' (25 + (hmul h fa fb).2.length) (hmul h fa fb).1 =
        evF u V (25 + h.T.length) fa * evF u V (25 + h.T.length) fb ∧
      (hmul h fa fb).1.2 < 2 ^ (25 + (hmul h fa fb).2.length) := by
  unfold hmul
  split_ifs with hp
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨V, fun _ _ ↦ rfl, hVS, le_refl _, fun _ _ ↦ rfl, ?_, by simp⟩
    simp only [evF, hp.1, hp.2, tbit_and, sev_zero, add_zero]
  · set n := 25 + h.T.length with hn
    set x := evF u V n fa * evF u V n fb with hx
    have hag : ∀ j < n, Function.update V n x j = V j := fun j hj ↦
      Function.update_of_ne (by omega) _ _
    refine ⟨Function.update V n x, hag, ⟨⟨?_, hfa, hfb⟩, VS_congr u _ hag hVS⟩,
      by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · rw [Function.update_self, evF_congr u _ _ hag, evF_congr u _ _ hag]
    · intro f hf
      have e : 25 + ((fa, fb) :: h.T).length = n + 1 := by simp [hn]; omega
      rw [e, evF_mono u _ hf (by omega), evF_congr u _ _ hag]
    · have e : 25 + ((fa, fb) :: h.T).length = n + 1 := by simp [hn]; omega
      rw [e]
      simp only [evF, tbit_zero, zero_add, sev_pow, show n < n + 1 by omega, if_true,
        Function.update_self]
    · have e : 25 + ((fa, fb) :: h.T).length = n + 1 := by simp [hn]; omega
      rw [e]
      exact Nat.pow_lt_pow_right (by omega) (by omega)

end A2BTProof
