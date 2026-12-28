/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The **functional theorem of the second segment `frontend_U_fwd`** (kmx [289, 433), 144 instructions)
together with the 4-instruction gap `X q78 X q88 X q78 X q88` (kmx [433, 437)).

* `front_run` — for every 25-bit code `y` and every `c`: `brun (frontendUFwd ++ gap0) (inp y c) =
  inp (uy y) c`, where `uy y = uReg (absY y) + 2^24 · (y / 2^24)`: wires 0–23 hold the front-end
  register `G4BrSpec.uReg |Y|` (`= 2^23 - |Y|` mod 2^24), wire 24 keeps the sign bit, `b` and the
  work wires are unchanged;
* `front_VF` — the run is valid for every outgoing reading that is 0 on `b0`;
* `front_pre` — the segment pays no earlier debt (`pre = 0`).

Method: as in `AddY.lean` (checked symbolic run with certificates `feT`, `feS`); the 23 ANDs are the
carries `kf` of the conditional increment, identified with the arithmetic carry of `W + 1`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddY
public import QuantumComputationSpecs.A5MSpec.M.A2BTSpec.ZC

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof G5P2Spec.Data A2BTSpec
open LP1Proof.B1 (AD tog fx fev av av_spec gs ss gs_ss Rel fev_nil fev_cons fev_append dv)
open LP2Spec.M40 (absY)
open G4BrSpec (uReg)

/-- the segment: `frontend_U_fwd` followed by the gap -/
def seg2 : List GInstr := frontendUFwd ++ gap0

/-- atom table of `seg2` (certificate) -/
def feT : List AD := [   .inp 0, .inp 1, .inp 2, .inp 3, .inp 4, .inp 5, .inp 6, .inp 7, .inp 8, .inp 9, .inp
  10, .inp 11, .inp 12, .inp 13, .inp 14, .inp 15, .inp 16, .inp 17, .inp 18, .inp 19, .inp 20, .inp 21, .inp
  22, .inp 23, .inp 24, .inp 25, .inp 26, .inp 27, .inp 28, .inp 29, .inp 30, .inp 31, .inp 32, .inp 33, .inp
  34, .inp 35, .inp 36, .inp 37, .inp 38, .inp 39, .inp 40, .inp 41, .inp 42, .inp 43, .inp 44, .inp 45, .inp
  46, .inp 47, .inp 48, .inp 49, .inp 50, .inp 51, .inp 52, .inp 53, .inp 54, .inp 55, .inp 56, .inp 57, .inp
  58, .inp 59, .inp 60, .inp 61, .inp 62, .inp 63, .inp 64, .inp 65, .inp 66, .inp 67, .inp 68, .inp 69, .inp
  70, .inp 71, .inp 72, .inp 73, .inp 74, .inp 75, .inp 76, .inp 77, .inp 78, .inp 79, .inp 80, .inp 81, .inp
  82, .inp 83, .inp 84, .inp 85, .inp 86, .inp 87, .inp 88, .inp 89, .inp 90, .inp 91, .inp 92, .inp 93, .inp
  94, .inp 95, .inp 96, .inp 97, .inp 98, .inp 99, .inp 100, .inp 101, .inp 102, .inp 103, .inp 104, .inp 105,
  .inp 106, .inp 107, .one, .mul [24, 108] [0, 24, 108], .mul [109] [1, 24, 108], .mul [110] [2, 24, 108],
  .mul [111] [3, 24, 108], .mul [112] [4, 24, 108], .mul [113] [5, 24, 108], .mul [114] [6, 24, 108], .mul
  [115] [7, 24, 108], .mul [116] [8, 24, 108], .mul [117] [9, 24, 108], .mul [118] [10, 24, 108], .mul [119]
  [11, 24, 108], .mul [120] [12, 24, 108], .mul [121] [13, 24, 108], .mul [122] [14, 24, 108], .mul [123] [15,
  24, 108], .mul [124] [16, 24, 108], .mul [125] [17, 24, 108], .mul [126] [18, 24, 108], .mul [127] [19, 24,
  108], .mul [128] [20, 24, 108], .mul [129] [21, 24, 108], .mul [130] [22, 24, 108]]

/-- final symbolic state of `seg2` (certificate) -/
def feS : List (List ℕ) := [[0], [1, 24, 108, 109], [2, 24, 108, 110], [3, 24, 108, 111], [4, 24, 108, 112],
  [5, 24, 108, 113], [6, 24, 108, 114], [7, 24, 108, 115], [8, 24, 108, 116], [9, 24, 108, 117], [10, 24, 108,
  118], [11, 24, 108, 119], [12, 24, 108, 120], [13, 24, 108, 121], [14, 24, 108, 122], [15, 24, 108, 123],
  [16, 24, 108, 124], [17, 24, 108, 125], [18, 24, 108, 126], [19, 24, 108, 127], [20, 24, 108, 128], [21, 24,
  108, 129], [22, 24, 108, 130], [23, 24, 131], [24], [25], [26], [27], [28], [29], [30], [31], [32], [33],
  [34], [35], [36], [37], [38], [39], [40], [41], [42], [43], [44], [45], [46], [47], [48], [49], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  []]

set_option maxRecDepth 100000 in
/-- **the checked symbolic run of `seg2`** -/
theorem front_ck : ckL feT seg2 (sig0, 109) = some (feS, 132) := by decide +kernel

theorem feT_inp : ∀ w < 108, feT[w]? = some (.inp w) := by decide +kernel
theorem feT_one : feT[108]? = some .one := by decide +kernel
theorem feT_109 : feT[109]? = some (.mul [24, 108] [0, 24, 108]) := by decide +kernel
theorem feT_mul : ∀ i < 22, feT[110 + i]? = some (.mul [109 + i] [1 + i, 24, 108]) := by
  decide +kernel

theorem feS_0 : gs feS 0 = [0] := by decide +kernel
theorem feS_lo : ∀ i < 22, gs feS (1 + i) = [1 + i, 24, 108, 109 + i] := by decide +kernel
theorem feS_23 : gs feS 23 = [23, 24, 131] := by decide +kernel
theorem feS_mid : ∀ w < 50, 24 ≤ w → gs feS w = [w] := by decide +kernel
theorem feS_hi : ∀ w < 108, 50 ≤ w → gs feS w = [] := by decide +kernel
theorem front_hmr : ∀ v ∈ hmrVars seg2, v = 0 := by decide +kernel

/-! ## Bits -/

theorem z2_sq : ∀ c : ZMod 2, c * c = c := by decide
theorem z2_dbl : ∀ c : ZMod 2, c + c = 0 := by decide

theorem bz_add_mul (m q : ℕ) {i n : ℕ} (hi : i < n) : bz (m + 2 ^ n * q) i = bz m i := by
  unfold bz
  have h2 : (2 : ℕ) ^ n * q = 2 ^ i * (2 * (2 ^ (n - 1 - i) * q)) := by
    have h3 : (2 : ℕ) ^ n = 2 ^ i * (2 * 2 ^ (n - 1 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1
      omega
    rw [h3]
    ring
  rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem bz_mod_pow (m : ℕ) {i n : ℕ} (hi : i < n) : bz (m % 2 ^ n) i = bz m i := by
  conv_rhs => rw [← Nat.mod_add_div m (2 ^ n)]
  rw [bz_add_mul _ _ hi]

theorem bz_testBit (m i : ℕ) : bz m i = if m.testBit i then 1 else 0 := by
  unfold bz
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> rw [h] <;> simp

/-- bits of the complement `2^n - 1 - m` -/
theorem bz_compl {m n : ℕ} (hm : m < 2 ^ n) {i : ℕ} (hi : i < n) :
    bz (2 ^ n - (m + 1)) i = bz m i + 1 := by
  rw [bz_testBit, bz_testBit, Nat.testBit_two_pow_sub_succ hm]
  simp only [hi, decide_true, Bool.true_and]
  cases m.testBit i
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]; decide

/-! ## The carries of the conditional increment -/

/-- carry into position `i` of the conditional increment (`kf 0` = "not negative") -/
def kf (y : ℕ) : ℕ → ZMod 2
  | 0 => bz y 24 + 1
  | i + 1 => kf y i * (bz y i + bz y 24 + 1)

theorem av_108 (β : BitAssignment 108) : av feT β 108 = 1 := by
  rw [av_spec feT β 108 _ feT_one (by simp [AD.idx])]
  rfl

theorem fe_atom (y c : ℕ) : ∀ i < 23, av feT (inp y c) (109 + i) = kf y (i + 1)
  | 0, _ => by
      rw [av_spec feT _ 109 _ feT_109 (by simp [AD.idx])]
      change fev feT (inp y c) [24, 108] * fev feT (inp y c) [0, 24, 108] = _
      simp only [fev_cons, fev_nil, add_zero, av_108]
      rw [av_inp feT feT_inp _ (by omega : 24 < 108), av_inp feT feT_inp _ (by omega : 0 < 108),
        inp_lo y c (by omega), inp_lo y c (by omega), kf, kf]
      ring
  | i + 1, hi => by
      have ih := fe_atom y c i (by omega)
      have hT := feT_mul i (by omega)
      rw [show 109 + (i + 1) = 110 + i by omega,
        av_spec feT _ (110 + i) _ hT (by simp [AD.idx]; omega)]
      change fev feT (inp y c) [109 + i] * fev feT (inp y c) [1 + i, 24, 108] = _
      simp only [fev_cons, fev_nil, add_zero, av_108]
      rw [ih, av_inp feT feT_inp _ (by omega : 24 < 108), av_inp feT feT_inp _ (by omega : 1 + i < 108),
        inp_lo y c (by omega), inp_lo y c (by omega), Nat.add_comm 1 i]
      conv_rhs => rw [kf]
      ring

/-! ## The arithmetic of the front-end register -/

/-- non-negative code: `uReg y = (W + 1) mod 2^24` with `W` the complement of the low 23 bits -/
theorem uReg_pos {y : ℕ} (hy : y < 2 ^ 24) :
    uReg y = (2 ^ 23 - (y % 2 ^ 23 + 1) + 2 ^ 23 * (y / 2 ^ 23) + 1) % 2 ^ 24 := by
  unfold uReg
  omega

/-- negative code: `uReg (2^25 - y) = y mod 2^23 + 2^23 · (3 - y / 2^23)` -/
theorem uReg_neg {y : ℕ} (h1 : 2 ^ 24 ≤ y) (h2 : y < 2 ^ 25) :
    uReg (2 ^ 25 - y) = y % 2 ^ 23 + 2 ^ 23 * (3 - y / 2 ^ 23) := by
  unfold uReg
  omega

theorem kf_neg {y : ℕ} (h : bz y 24 = 1) : ∀ i, kf y i = 0
  | 0 => by rw [kf, h]; decide
  | i + 1 => by rw [kf, kf_neg h i, zero_mul]

theorem bz24_pos {y : ℕ} (hy : y < 2 ^ 24) : bz y 24 = 0 := by
  unfold bz
  rw [Nat.div_eq_of_lt hy]
  rfl

theorem bz24_neg {y : ℕ} (h1 : 2 ^ 24 ≤ y) (h2 : y < 2 ^ 25) : bz y 24 = 1 := by
  unfold bz
  have : y / 2 ^ 24 = 1 := by omega
  rw [this]
  rfl

/-- for a non-negative code the carries are the arithmetic carries of `W + 1` -/
theorem kf_pos {y : ℕ} (hy : y < 2 ^ 24) : ∀ i < 23,
    kf y (i + 1) = cz 1 (2 ^ 23 - (y % 2 ^ 23 + 1) + 2 ^ 23 * (y / 2 ^ 23)) (i + 1)
  | 0, _ => by
      rw [kf, kf, cz, cz, bz24_pos hy, bz_add_mul _ _ (by omega : 0 < 23),
        bz_compl (Nat.mod_lt _ (by positivity)) (by omega : 0 < 23), bz_mod_pow _ (by omega : 0 < 23)]
      have : bz 1 0 = 1 := by decide
      rw [this]
      ring
  | i + 1, hi => by
      have ih := kf_pos hy i (by omega)
      rw [kf, ih]
      conv_rhs => rw [cz]
      rw [bz24_pos hy, bz_add_mul _ _ (by omega : i + 1 < 23),
        bz_compl (Nat.mod_lt _ (by positivity)) (by omega : i + 1 < 23),
        bz_mod_pow _ (by omega : i + 1 < 23)]
      have h0 : bz 1 (i + 1) = 0 := by
        unfold bz
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
        rfl
      rw [h0]
      linear_combination
        (-1 : ZMod 2) * z2_sq (cz 1 (2 ^ 23 - (y % 2 ^ 23 + 1) + 2 ^ 23 * (y / 2 ^ 23)) (i + 1)) -
          z2_dbl (cz 1 (2 ^ 23 - (y % 2 ^ 23 + 1) + 2 ^ 23 * (y / 2 ^ 23)) (i + 1))

/-- **bits 0–22 of the front-end register** -/
theorem uReg_bits_lo {y : ℕ} (hy : y < 2 ^ 25) {i : ℕ} (hi : i < 23) :
    bz (uReg (absY y)) i = bz y i + (bz y 24 + 1) + kf y i := by
  unfold absY
  by_cases hs : y < 2 ^ 24
  · rw [if_pos hs, uReg_pos hs, bz_mod_pow _ (by omega : i < 24), bz_add, bz24_pos hs,
      bz_add_mul _ _ hi, bz_compl (Nat.mod_lt _ (by positivity)) hi, bz_mod_pow _ hi]
    rcases i with _ | i
    · have : bz 1 0 = 1 := by decide
      rw [this, cz, kf, bz24_pos hs]
      ring
    · have h0 : bz 1 (i + 1) = 0 := by
        unfold bz
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
        rfl
      rw [h0, kf_pos hs i (by omega)]
      ring
  · have h1 : 2 ^ 24 ≤ y := by omega
    rw [if_neg hs, uReg_neg h1 hy, bz_add_mul _ _ hi, bz_mod_pow _ hi, bz24_neg h1 hy,
      kf_neg (bz24_neg h1 hy)]
    linear_combination -z2_dbl (1 : ZMod 2)

/-- **bit 23 (the flag) of the front-end register** -/
theorem uReg_bit_23 {y : ℕ} (hy : y < 2 ^ 25) :
    bz (uReg (absY y)) 23 = bz y 23 + bz y 24 + kf y 23 := by
  unfold absY
  by_cases hs : y < 2 ^ 24
  · have hq : y / 2 ^ 23 = 0 ∨ y / 2 ^ 23 = 1 := by omega
    rw [if_pos hs, uReg_pos hs, bz_mod_pow _ (by omega : 23 < 24), bz_add, bz24_pos hs,
      kf_pos hs 22 (by omega)]
    have h0 : bz 1 23 = 0 := by decide
    have hW : bz (2 ^ 23 - (y % 2 ^ 23 + 1) + 2 ^ 23 * (y / 2 ^ 23)) 23 = bz y 23 := by
      unfold bz
      congr 1
      omega
    rw [h0, hW]
    ring
  · have h1 : 2 ^ 24 ≤ y := by omega
    rw [if_neg hs, uReg_neg h1 hy, bz24_neg h1 hy, kf_neg (bz24_neg h1 hy)]
    have hq : y / 2 ^ 23 = 2 ∨ y / 2 ^ 23 = 3 := by omega
    have e : bz (y % 2 ^ 23 + 2 ^ 23 * (3 - y / 2 ^ 23)) 23 = bz y 23 + 1 := by
      unfold bz
      rcases hq with h | h
      · have a1 : (y % 2 ^ 23 + 2 ^ 23 * (3 - y / 2 ^ 23)) / 2 ^ 23 % 2 = 1 := by omega
        have a2 : y / 2 ^ 23 % 2 = 0 := by omega
        rw [a1, a2]; decide
      · have a1 : (y % 2 ^ 23 + 2 ^ 23 * (3 - y / 2 ^ 23)) / 2 ^ 23 % 2 = 0 := by omega
        have a2 : y / 2 ^ 23 % 2 = 1 := by omega
        rw [a1, a2]; decide
    rw [e]
    ring

/-! ## The segment -/

/-- the code on wires 0–24 after the front end: `uReg |Y|` on wires 0–23, the sign on wire 24 -/
def uy (y : ℕ) : ℕ := uReg (absY y) + 2 ^ 24 * (y / 2 ^ 24)

theorem uReg_lt (A : ℕ) : uReg A < 2 ^ 24 := Nat.mod_lt _ (by positivity)

theorem bz_uy_lo (y : ℕ) {i : ℕ} (hi : i < 24) : bz (uy y) i = bz (uReg (absY y)) i :=
  bz_add_mul _ _ hi

theorem bz_uy_24 (y : ℕ) : bz (uy y) 24 = bz y 24 := by
  unfold bz uy
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (uReg_lt _), Nat.zero_add]

/-- soundness of the run of `seg2` on `inp y c` -/
theorem front_sound (y c : ℕ) (out : ℕ → BitAssignment 108 → ZMod 2) (ho : ∀ γ, out 0 γ = 0) :
    VF out seg2 (inp y c) ∧ Rel feT (inp y c) feS (brun seg2 (inp y c)) ∧
      (∀ w (γ : BitAssignment 108), pre seg2 w γ = 0) :=
  ckL_sound feT (inp y c) seg2 (sig0, 109) (feS, 132) (inp y c) out front_ck
    (rel_sig0 feT feT_inp y c) (fun v hv γ ↦ by rw [front_hmr v hv]; exact ho γ)

/-- **the front end computes `uReg |Y|`**, keeps the sign bit, `b` and the zero work wires. -/
theorem front_run {y : ℕ} (hy : y < 2 ^ 25) (c : ℕ) : brun seg2 (inp y c) = inp (uy y) c := by
  obtain ⟨_, hr, _⟩ := front_sound y c (fun _ _ ↦ 0) (fun _ ↦ rfl)
  funext w
  obtain ⟨w, hw⟩ := w
  rw [hr.2 ⟨w, hw⟩]
  change fev feT (inp y c) (gs feS w) = _
  by_cases h1 : w < 23
  · rw [inp_lo _ c (by omega), bz_uy_lo y (by omega), uReg_bits_lo hy h1]
    rcases w with _ | i
    · rw [feS_0, fev_cons, fev_nil, add_zero, av_inp feT feT_inp _ (by omega : 0 < 108),
        inp_lo y c (by omega), kf]
      linear_combination -z2_dbl (bz y 24 + 1)
    · rw [show i + 1 = 1 + i by omega, feS_lo i (by omega)]
      simp only [fev_cons, fev_nil, add_zero, av_108]
      rw [fe_atom y c i (by omega), av_inp feT feT_inp _ (by omega : 24 < 108),
        av_inp feT feT_inp _ (by omega : 1 + i < 108), inp_lo y c (by omega), inp_lo y c (by omega),
        Nat.add_comm 1 i]
      ring
  · by_cases h2 : w = 23
    · subst h2
      rw [inp_lo _ c (by omega), bz_uy_lo y (by omega), uReg_bit_23 hy, feS_23]
      simp only [fev_cons, fev_nil, add_zero]
      rw [show (131 : ℕ) = 109 + 22 from rfl, fe_atom y c 22 (by omega),
        av_inp feT feT_inp _ (by omega : 24 < 108), av_inp feT feT_inp _ (by omega : 23 < 108),
        inp_lo y c (by omega), inp_lo y c (by omega)]
      change bz y 23 + (bz y 24 + kf y 23) = _
      ring
    · by_cases h3 : w < 50
      · rw [feS_mid w h3 (by omega), fev_cons, fev_nil, add_zero, av_inp feT feT_inp _ hw]
        by_cases h4 : w = 24
        · subst h4
          rw [inp_lo y c (by omega), inp_lo _ c (by omega), bz_uy_24]
        · obtain ⟨i, rfl⟩ : ∃ i, w = 25 + i := ⟨w - 25, by omega⟩
          rw [inp_mid y c (by omega), inp_mid _ c (by omega)]
      · rw [feS_hi _ hw (by omega), fev_nil, inp_hi _ c (by omega)]

/-- **`seg2` is valid** for every outgoing reading that is 0 on `b0`. -/
theorem front_VF (y c : ℕ) (out : ℕ → BitAssignment 108 → ZMod 2) (ho : ∀ γ, out 0 γ = 0) :
    VF out seg2 (inp y c) := (front_sound y c out ho).1

/-- `seg2` pays no earlier debt. -/
theorem front_pre (w : ℕ) (γ : BitAssignment 108) : pre seg2 w γ = 0 :=
  (front_sound 0 0 (fun _ _ ↦ 0) (fun _ ↦ rfl)).2.2 w γ

end A2BTProof
