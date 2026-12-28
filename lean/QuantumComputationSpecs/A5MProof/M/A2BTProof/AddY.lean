/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The **functional theorem of the first segment `b_add_Y`** of the circuit body (kmx [52, 289), 237
instructions).

* `addY_run` — for all naturals `y`, `b`: `brun bAddY (inp y b) = inp y ((b + y) % 2^25)` (`y`
  preserved, `b ← b + y` mod 2^25, the work wires end 0);
* `addY_VF` — the run is valid for every outgoing reading that is 0 on the variables written in the
  segment (only `b0`).

Then the carry recursion `cz` is identified with the atoms (`fev_carry`) and with the arithmetic
carry (`bz_add`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Sym
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.Layout

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof G5P2Spec.Data A2BTSpec
open LP1Proof.B1 (AD tog fx fev av av_spec gs ss gs_ss Rel fev_nil fev_cons fev_append dv)

/-- bit `i` of a natural number, in `ZMod 2` (the reading of `A2BTSpec.inp`) -/
def bz (m i : ℕ) : ZMod 2 := ((m / 2 ^ i % 2 : ℕ) : ZMod 2)

/-- initial symbolic state for an input `inp y b`: wire `w < 50` is the atom `w`, work wires are 0 -/
def sig0 : List (List ℕ) := (List.range 108).map fun w ↦ if w < 50 then [w] else []

/-- atom table of `b_add_Y` (certificate) -/
def addT : List AD := [   .inp 0, .inp 1, .inp 2, .inp 3, .inp 4, .inp 5, .inp 6, .inp 7, .inp 8, .inp 9, .inp
  10, .inp 11, .inp 12, .inp 13, .inp 14, .inp 15, .inp 16, .inp 17, .inp 18, .inp 19, .inp 20, .inp 21, .inp
  22, .inp 23, .inp 24, .inp 25, .inp 26, .inp 27, .inp 28, .inp 29, .inp 30, .inp 31, .inp 32, .inp 33, .inp
  34, .inp 35, .inp 36, .inp 37, .inp 38, .inp 39, .inp 40, .inp 41, .inp 42, .inp 43, .inp 44, .inp 45, .inp
  46, .inp 47, .inp 48, .inp 49, .inp 50, .inp 51, .inp 52, .inp 53, .inp 54, .inp 55, .inp 56, .inp 57, .inp
  58, .inp 59, .inp 60, .inp 61, .inp 62, .inp 63, .inp 64, .inp 65, .inp 66, .inp 67, .inp 68, .inp 69, .inp
  70, .inp 71, .inp 72, .inp 73, .inp 74, .inp 75, .inp 76, .inp 77, .inp 78, .inp 79, .inp 80, .inp 81, .inp
  82, .inp 83, .inp 84, .inp 85, .inp 86, .inp 87, .inp 88, .inp 89, .inp 90, .inp 91, .inp 92, .inp 93, .inp
  94, .inp 95, .inp 96, .inp 97, .inp 98, .inp 99, .inp 100, .inp 101, .inp 102, .inp 103, .inp 104, .inp 105,
  .inp 106, .inp 107, .one, .mul [25] [0], .mul [26, 109] [1, 109], .mul [27, 109, 110] [2, 109, 110], .mul
  [28, 109, 110, 111] [3, 109, 110, 111], .mul [29, 109, 110, 111, 112] [4, 109, 110, 111, 112], .mul [30,
  109, 110, 111, 112, 113] [5, 109, 110, 111, 112, 113], .mul [31, 109, 110, 111, 112, 113, 114] [6, 109, 110,
  111, 112, 113, 114], .mul [32, 109, 110, 111, 112, 113, 114, 115] [7, 109, 110, 111, 112, 113, 114, 115],
  .mul [33, 109, 110, 111, 112, 113, 114, 115, 116] [8, 109, 110, 111, 112, 113, 114, 115, 116], .mul [34,
  109, 110, 111, 112, 113, 114, 115, 116, 117] [9, 109, 110, 111, 112, 113, 114, 115, 116, 117], .mul [35,
  109, 110, 111, 112, 113, 114, 115, 116, 117, 118] [10, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118],
  .mul [36, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] [11, 109, 110, 111, 112, 113, 114, 115,
  116, 117, 118, 119], .mul [37, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] [12, 109, 110,
  111, 112, 113, 114, 115, 116, 117, 118, 119, 120], .mul [38, 109, 110, 111, 112, 113, 114, 115, 116, 117,
  118, 119, 120, 121] [13, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121], .mul [39, 109,
  110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] [14, 109, 110, 111, 112, 113, 114, 115,
  116, 117, 118, 119, 120, 121, 122], .mul [40, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 123] [15, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123], .mul [41,
  109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] [16, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124], .mul [42, 109, 110, 111, 112, 113, 114, 115,
  116, 117, 118, 119, 120, 121, 122, 123, 124, 125] [17, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
  119, 120, 121, 122, 123, 124, 125], .mul [43, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 123, 124, 125, 126] [18, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122,
  123, 124, 125, 126], .mul [44, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123,
  124, 125, 126, 127] [19, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
  125, 126, 127], .mul [45, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
  125, 126, 127, 128] [20, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
  125, 126, 127, 128], .mul [46, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123,
  124, 125, 126, 127, 128, 129] [21, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122,
  123, 124, 125, 126, 127, 128, 129], .mul [47, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 123, 124, 125, 126, 127, 128, 129, 130] [22, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
  119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130], .mul [48, 109, 110, 111, 112, 113, 114, 115,
  116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] [23, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131]]

/-- final symbolic state of `b_add_Y` (certificate) -/
def addS : List (List ℕ) := [[0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12], [13], [14],
  [15], [16], [17], [18], [19], [20], [21], [22], [23], [24], [0, 25], [1, 26, 109], [2, 27, 109, 110], [3,
  28, 109, 110, 111], [4, 29, 109, 110, 111, 112], [5, 30, 109, 110, 111, 112, 113], [6, 31, 109, 110, 111,
  112, 113, 114], [7, 32, 109, 110, 111, 112, 113, 114, 115], [8, 33, 109, 110, 111, 112, 113, 114, 115, 116],
  [9, 34, 109, 110, 111, 112, 113, 114, 115, 116, 117], [10, 35, 109, 110, 111, 112, 113, 114, 115, 116, 117,
  118], [11, 36, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119], [12, 37, 109, 110, 111, 112, 113,
  114, 115, 116, 117, 118, 119, 120], [13, 38, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
  121], [14, 39, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122], [15, 40, 109, 110,
  111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123], [16, 41, 109, 110, 111, 112, 113, 114,
  115, 116, 117, 118, 119, 120, 121, 122, 123, 124], [17, 42, 109, 110, 111, 112, 113, 114, 115, 116, 117,
  118, 119, 120, 121, 122, 123, 124, 125], [18, 43, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126], [19, 44, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 123, 124, 125, 126, 127], [20, 45, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 123, 124, 125, 126, 127, 128], [21, 46, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126, 127, 128, 129], [22, 47, 109, 110, 111, 112, 113, 114, 115, 116, 117,
  118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130], [23, 48, 109, 110, 111, 112, 113, 114,
  115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131], [24, 49, 109, 110,
  111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131,
  132], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], []]

set_option maxRecDepth 100000 in
/-- **the checked symbolic run of `b_add_Y`** -/
theorem addY_ck : ckL addT bAddY (sig0, 109) = some (addS, 133) := by decide +kernel

/-! ## Reading the input -/

theorem inp_lo (y b : ℕ) {w : ℕ} (hw : w < 25) (h : w < N) : inp y b ⟨w, h⟩ = bz y w := by
  simp only [inp, bz, if_pos hw]

theorem inp_mid (y b : ℕ) {i : ℕ} (hi : i < 25) (h : 25 + i < N) : inp y b ⟨25 + i, h⟩ = bz b i := by
  simp only [inp, bz]
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem inp_hi (y b : ℕ) {w : ℕ} (hw : 50 ≤ w) (h : w < N) : inp y b ⟨w, h⟩ = 0 := by
  simp only [inp]
  rw [if_neg (by omega), if_neg (by omega)]

/-- a table whose first 108 atoms are the input bits reads them -/
theorem av_inp (T : List AD) (hT : ∀ w < 108, T[w]? = some (.inp w)) (β₀ : BitAssignment 108)
    {w : ℕ} (hw : w < 108) : av T β₀ w = β₀ ⟨w, hw⟩ := by
  rw [av_spec T β₀ w _ (hT w hw) (by simp [AD.idx])]
  simp only [dv, dif_pos hw]

/-- the initial symbolic state is related to `inp y b` -/
theorem rel_sig0 (T : List AD) (hT : ∀ w < 108, T[w]? = some (.inp w)) (y b : ℕ) :
    Rel T (inp y b) sig0 (inp y b) := by
  refine ⟨by simp [sig0], fun w ↦ ?_⟩
  have hw := w.isLt
  by_cases h : w.val < 50
  · have e : gs sig0 w.val = [w.val] := by
      have : ∀ v < 50, gs sig0 v = [v] := by decide
      exact this _ h
    rw [e, fev_cons, fev_nil, add_zero, av_inp T hT _ hw]
  · have e : gs sig0 w.val = [] := by
      have : ∀ v < 108, 50 ≤ v → gs sig0 v = [] := by decide
      exact this _ hw (by omega)
    rw [e, fev_nil]
    exact inp_hi y b (by omega) hw

/-! ## The carry -/

/-- the carry into position `i` of `b + y`, as the circuit computes it -/
def cz (y b : ℕ) : ℕ → ZMod 2
  | 0 => 0
  | i + 1 => (bz b i + cz y b i) * (bz y i + cz y b i) + cz y b i

/-- arithmetic carry into position `i` -/
def cN (y b i : ℕ) : ℕ := (b % 2 ^ i + y % 2 ^ i) / 2 ^ i

theorem cN_le (y b i : ℕ) : cN y b i ≤ 1 := by
  have h1 := Nat.mod_lt b (Nat.two_pow_pos i)
  have h2 := Nat.mod_lt y (Nat.two_pow_pos i)
  unfold cN
  have : (b % 2 ^ i + y % 2 ^ i) / 2 ^ i < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)]
    omega
  omega

theorem cN_succ (y b i : ℕ) :
    cN y b (i + 1) = (b / 2 ^ i % 2 + y / 2 ^ i % 2 + cN y b i) / 2 := by
  unfold cN
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := y), pow_succ, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [show b % 2 ^ i + 2 ^ i * (b / 2 ^ i % 2) + (y % 2 ^ i + 2 ^ i * (y / 2 ^ i % 2)) =
    (b % 2 ^ i + y % 2 ^ i) + 2 ^ i * (b / 2 ^ i % 2 + y / 2 ^ i % 2) by ring,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  omega

theorem cz_eq_cN (y b : ℕ) : ∀ i, cz y b i = ((cN y b i : ℕ) : ZMod 2)
  | 0 => by simp [cz, cN, Nat.mod_one]
  | i + 1 => by
      rw [cz, cz_eq_cN y b i, cN_succ, bz, bz]
      have hc := cN_le y b i
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy | hy <;>
        rcases (show cN y b i = 0 ∨ cN y b i = 1 by omega) with hc | hc <;>
        rw [hb, hy, hc] <;> decide

/-- bit `i` of the sum is the XOR of the bits and the carry -/
theorem bz_add (y b i : ℕ) : bz (b + y) i = bz y i + bz b i + cz y b i := by
  rw [cz_eq_cN, bz, bz, bz]
  have h : (b + y) / 2 ^ i = b / 2 ^ i + y / 2 ^ i + cN y b i := by
    unfold cN
    conv_lhs => rw [← Nat.div_add_mod b (2 ^ i), ← Nat.div_add_mod y (2 ^ i)]
    rw [show 2 ^ i * (b / 2 ^ i) + b % 2 ^ i + (2 ^ i * (y / 2 ^ i) + y % 2 ^ i) =
      (b % 2 ^ i + y % 2 ^ i) + 2 ^ i * (b / 2 ^ i + y / 2 ^ i) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    omega
  have hm : (b + y) / 2 ^ i % 2 = (b / 2 ^ i % 2 + y / 2 ^ i % 2 + cN y b i) % 2 := by
    rw [h]; omega
  rw [hm]
  have hc := cN_le y b i
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy | hy <;>
    rcases (show cN y b i = 0 ∨ cN y b i = 1 by omega) with hc | hc <;>
    rw [hb, hy, hc] <;> decide

/-- reducing mod `2^25` does not change the bits below 25 -/
theorem bz_mod (m : ℕ) {i : ℕ} (hi : i < 25) : bz (m % 2 ^ 25) i = bz m i := by
  unfold bz
  conv_rhs => rw [← Nat.mod_add_div m (2 ^ 25)]
  rw [bit_lo _ _ _ hi]

/-! ## The atoms of `b_add_Y` are the carries -/

theorem addT_inp : ∀ w < 108, addT[w]? = some (.inp w) := by decide +kernel

theorem addT_mul : ∀ i < 24,
    addT[109 + i]? = some (.mul ((25 + i) :: List.range' 109 i) (i :: List.range' 109 i)) := by
  decide +kernel

theorem fev_carry (y b : ℕ) : ∀ i ≤ 24, fev addT (inp y b) (List.range' 109 i) = cz y b i
  | 0, _ => rfl
  | i + 1, hi => by
      have ih := fev_carry y b i (by omega)
      rw [List.range'_concat, fev_append, ih, fev_cons, fev_nil, add_zero, Nat.one_mul,
        av_spec addT _ (109 + i) _ (addT_mul i (by omega))
          (by simp only [AD.idx, List.mem_append, List.mem_cons, List.mem_range'_1]; omega)]
      have e : dv (inp y b) (av addT (inp y b))
          (.mul ((25 + i) :: List.range' 109 i) (i :: List.range' 109 i)) =
          fev addT (inp y b) ((25 + i) :: List.range' 109 i) *
            fev addT (inp y b) (i :: List.range' 109 i) := rfl
      rw [e, fev_cons, fev_cons, ih, av_inp addT addT_inp _ (by omega : 25 + i < 108),
        av_inp addT addT_inp _ (by omega : i < 108), inp_mid y b (by omega), inp_lo y b (by omega),
        cz]
      ring

/-! ## The segment -/

theorem addS_lo : ∀ w < 25, gs addS w = [w] := by decide +kernel
theorem addS_mid : ∀ i < 25, gs addS (25 + i) = i :: (25 + i) :: List.range' 109 i := by decide +kernel
theorem addS_hi : ∀ w < 108, 50 ≤ w → gs addS w = [] := by decide +kernel

theorem addY_hmr : ∀ v ∈ hmrVars bAddY, v = 0 := by decide +kernel

/-- soundness of the run of `b_add_Y` on `inp y b` -/
theorem addY_sound (y b : ℕ) (out : ℕ → BitAssignment 108 → ZMod 2) (ho : ∀ γ, out 0 γ = 0) :
    VF out bAddY (inp y b) ∧ Rel addT (inp y b) addS (brun bAddY (inp y b)) ∧
      (∀ w (γ : BitAssignment 108), pre bAddY w γ = 0) :=
  ckL_sound addT (inp y b) bAddY (sig0, 109) (addS, 133) (inp y b) out addY_ck
    (rel_sig0 addT addT_inp y b) (fun v hv γ ↦ by rw [addY_hmr v hv]; exact ho γ)

/-- **`b_add_Y` adds `y` to `b`** (mod 2^25), preserves `y` and leaves the work wires 0. -/
theorem addY_run (y b : ℕ) : brun bAddY (inp y b) = inp y ((b + y) % 2 ^ 25) := by
  obtain ⟨_, hr, _⟩ := addY_sound y b (fun _ _ ↦ 0) (fun _ ↦ rfl)
  funext w
  obtain ⟨w, hw⟩ := w
  rw [hr.2 ⟨w, hw⟩]
  change fev addT (inp y b) (gs addS w) = _
  by_cases h1 : w < 25
  · rw [addS_lo _ h1, fev_cons, fev_nil, add_zero, av_inp addT addT_inp _ hw,
      inp_lo y b h1, inp_lo y _ h1]
  · by_cases h2 : w < 50
    · obtain ⟨i, rfl⟩ : ∃ i, w = 25 + i := ⟨w - 25, by omega⟩
      have hi25 : i < 25 := by omega
      rw [inp_mid y _ hi25, bz_mod _ hi25, bz_add,
        addS_mid i hi25, fev_cons, fev_cons, fev_carry y b i (by omega),
        av_inp addT addT_inp _ (by omega : i < 108), av_inp addT addT_inp _ (by omega : 25 + i < 108),
        inp_lo y b hi25, inp_mid y b hi25]
      ring
    · rw [addS_hi _ hw (by omega), fev_nil, inp_hi y _ (by omega)]

/-- **`b_add_Y` is valid** for every outgoing reading that is 0 on `b0`. -/
theorem addY_VF (y b : ℕ) (out : ℕ → BitAssignment 108 → ZMod 2) (ho : ∀ γ, out 0 γ = 0) :
    VF out bAddY (inp y b) := (addY_sound y b out ho).1

end A2BTProof
