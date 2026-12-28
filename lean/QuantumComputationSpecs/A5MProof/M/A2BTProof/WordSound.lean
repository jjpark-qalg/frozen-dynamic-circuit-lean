/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Soundness of the word / window check (`WordChk.chkW`): the readings R1–R6 of
`EvalWord.body_b0_of_word`.

* `hpre3_sound` — meaning of the truth tables of `hpre3` (as `HybPre.hpre_sound`, with the last
  state `m3b` = after barrel_fwd · gap).
* `chkW_word` — if `chkW K h M = true` then for every code `y` of the case `h` the six readings
  hold: the C0 wires before `b_add_C0` hold `wC0 w`; after barrel_fwd · gap wires 1–16 hold the
  window `zWin (uLow |Y|) (vOfC |Y|)`, the `lo` / `hi` registers hold `wLo w` / `wHi w`, the C2
  wires `wC2 w`, the guard bits half of `wC0f w` (`w = wordOf |Y|`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.WordModel
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.EvalWord

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open Operator LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP1Proof.B1 (regV c0W)
open LP1EProof.D.Horner (loW hiW)
open LP2Spec.M40 (absY zWin zSrc bitN)
open G4BrSpec (uReg uLow wordOf wC0 wC0f wLo wHi wC2)

theorem ch2a_flat : ch2a.flatten = G5P1Spec.Data.barrelFwd ++ G5P1Spec.Data.gap1 := by
  simp only [ch2a, G5P1Spec.Data.barrelFwd, G5P1Spec.Data.gap1, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

/-- **meaning of the truth tables of `hpre3`** -/
theorem hpre3_sound (K h M : ℕ) (hM : M ≤ 256) (s0 s1 s3 : HS)
    (hp : hpre3 K h M = some (s0, s1, s3)) (y b : ℕ) (hy : y / 2 ^ K = h) (hy25 : y < 2 ^ 25) :
    (∀ w < 108, (get7 s0.w w).2 = 0 →
      getW (inp (uy y) ((b + y) % 2 ^ 25)) w = tbit (get7 s0.w w).1 (y % 2 ^ K)) ∧
    (∀ w < 108, (get7 s1.w w).2 = 0 →
      getW (m2 y ((b + y) % 2 ^ 25)) w = tbit (get7 s1.w w).1 (y % 2 ^ K)) ∧
    (∀ w < 108, (get7 s3.w w).2 = 0 →
      getW (m3b y ((b + y) % 2 ^ 25)) w = tbit (get7 s3.w w).1 (y % 2 ^ K)) := by
  have hones := tbit_ones K (y % 2 ^ K) (Nat.mod_lt _ (Nat.two_pow_pos K))
  have I0 := init_inv K h M y b hy
  unfold hpre3 at hp
  split at hp
  · cases hp
  · rename_i t0 e0
    split at hp
    · cases hp
    · rename_i t1 e1
      split at hp
      · cases hp
      · rename_i t2 e2
        split at hp
        · cases hp
        · rename_i t4 e3
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          have Ia := hruns_sound _ _ _ M hM hones _ _ t0 _ e0 I0
          have I1 := hruns_sound _ _ _ M hM hones _ _ t1 _ e1 Ia
          have I2 := hruns_sound _ _ _ M hM hones chunksC0 _ t2 _ e2 I1
          have hba : ([G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00,
              G5P2Spec.Data.gap0_00].flatten.foldl SimSt.step (SimSt.init M (inp y b))).bits (n := 108) =
              inp (uy y) ((b + y) % 2 ^ 25) := by
            rw [fold_bits (init_sized M (inp y b)).1, init_bits]
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            change brun (G5P2Spec.Data.bAddY ++ seg2) (inp y b) = _
            rw [brun_append, addY_run, front_run hy25]
          have hb1 : ((ch1.drop 2).flatten.foldl SimSt.step
              ([G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00,
                G5P2Spec.Data.gap0_00].flatten.foldl SimSt.step (SimSt.init M (inp y b)))).bits
                (n := 108) = m2 y ((b + y) % 2 ^ 25) := by
            rw [fold_bits Ia.choose_spec.2.2.1.1, hba, m2_front y _ hy25, wl_ch]
          have hb2 : (chunksC0.flatten.foldl SimSt.step ((ch1.drop 2).flatten.foldl SimSt.step
              ([G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00,
                G5P2Spec.Data.gap0_00].flatten.foldl SimSt.step (SimSt.init M (inp y b))))).bits
                (n := 108) = m3 y ((b + y) % 2 ^ 25) := by
            rw [fold_bits I1.choose_spec.2.2.1.1, hb1, c0_chunks]
            rfl
          obtain ⟨c102, c107⟩ := c0_clean (m2 y ((b + y) % 2 ^ 25)) (scr2 y _)
          change getW (m3 y ((b + y) % 2 ^ 25)) 102 = 0 at c102
          change getW (m3 y ((b + y) % 2 ^ 25)) 107 = 0 at c107
          rw [← hb2] at c102 c107
          have I2' := inv_clean (inv_clean I2 102 (by omega) c102) 107 (by omega) c107
          have I3 := hruns_sound _ _ _ M hM hones ch2a _ t4 _ e3 I2'
          have hb4 : (ch2a.flatten.foldl SimSt.step (chunksC0.flatten.foldl SimSt.step
              ((ch1.drop 2).flatten.foldl SimSt.step
                ([G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00,
                  G5P2Spec.Data.gap0_00].flatten.foldl SimSt.step
                    (SimSt.init M (inp y b)))))).bits (n := 108) = m3b y ((b + y) % 2 ^ 25) := by
            rw [fold_bits I2.choose_spec.2.2.1.1, hb2, ch2a_flat]
            rfl
          obtain ⟨Va, -, -, -, -, hWa, -⟩ := Ia
          obtain ⟨V1, -, -, -, -, hW1, -⟩ := I1
          obtain ⟨V4, -, -, -, -, hW4, -⟩ := I3
          refine ⟨fun w hw hf ↦ ?_, fun w hw hf ↦ ?_, fun w hw hf ↦ ?_⟩
          · rw [← hba, hWa w hw, evF_pure _ _ _ _ hf]
          · rw [← hb1, hW1 w hw, evF_pure _ _ _ _ hf]
          · rw [← hb4, hW4 w hw, evF_pure _ _ _ _ hf]

/-! ## From tables to wire values -/

theorem tbit_bz (T k x i : ℕ) (h : tbit T k = bz x i) : T.testBit k = x.testBit i := by
  unfold tbit bz at h
  rw [← Nat.toNat_testBit x i] at h
  revert h
  cases T.testBit k <;> cases x.testBit i <;> decide

/-- on a region, wire `ws[j]` has, at the key, bit `j` of `x` -/
theorem field_bit (ones ind : ℕ) (s : HS) (ws : List ℕ) (x k : ℕ)
    (hf : fieldOK ones ind s ws x = true) (hi : ind.testBit k = true) (ho : ones.testBit k = true)
    (j : ℕ) (hj : j < ws.length) : (tw s (ws.getD j 0)).testBit k = x.testBit j := by
  unfold fieldOK at hf
  have h := List.all_eq_true.mp hf j (List.mem_range.mpr hj)
  have h2 := congrArg (fun t ↦ t.testBit k) (beq_iff_eq.mp h)
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hi, Bool.true_and] at h2
  cases hx : x.testBit j
  · rw [hx] at h2
    simpa [cst] using h2
  · rw [hx] at h2
    simpa [cst, ho] using h2

/-- the value of a checked wire -/
theorem wire_val (β : BitAssignment 108) (s : HS) (key : ℕ)
    (S : ∀ w < 108, (get7 s.w w).2 = 0 → getW β w = tbit (get7 s.w w).1 key)
    (ws : List ℕ) (hp : pureOK s ws = true) (ones ind x : ℕ)
    (hf : fieldOK ones ind s ws x = true) (hi : ind.testBit key = true)
    (ho : ones.testBit key = true) (j : ℕ) (hj : j < ws.length) (hw : ws.getD j 0 < 108) :
    β ⟨ws.getD j 0, hw⟩ = if x.testBit j then 1 else 0 := by
  have hm : ws.getD j 0 ∈ ws := by
    have e0 : ws.getD j 0 = ws[j] := by simp [List.getD, hj]
    rw [e0]
    exact List.getElem_mem hj
  unfold pureOK at hp
  have hpu : (get7 s.w (ws.getD j 0)).2 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hp _ hm)
  have e := S _ hw hpu
  rw [getW_of_lt _ hw] at e
  have hb := field_bit ones ind s ws x key hf hi ho j hj
  unfold tw at hb
  rw [e]
  unfold tbit
  rw [hb]

theorem reg_of_bits {n : ℕ} (b : Fin n → ZMod 2) (x : ℕ) (hx : x < 2 ^ n)
    (h : ∀ i : Fin n, b i = if x.testBit i then 1 else 0) :
    ∑ i : Fin n, (b i).val * 2 ^ (i : ℕ) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [LP1Proof.sum_testBit n b j]
  by_cases hj : j < n
  · rw [dif_pos hj, h ⟨j, hj⟩]
    dsimp only
    cases x.testBit j <;> decide
  · rw [dif_neg hj]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- the value of a checked register -/
theorem reg_field {n : ℕ} (ws : Fin n → Fin 108) (L : List ℕ) (hL : L.length = n)
    (hwl : ∀ i : Fin n, (ws i).val = L.getD i.val 0)
    (β : BitAssignment 108) (s : HS) (key : ℕ)
    (S : ∀ w < 108, (get7 s.w w).2 = 0 → getW β w = tbit (get7 s.w w).1 key)
    (hp : pureOK s L = true) (ones ind x : ℕ)
    (hf : fieldOK ones ind s L x = true) (hi : ind.testBit key = true)
    (ho : ones.testBit key = true) (hx : x < 2 ^ n) :
    ∑ i : Fin n, (β (ws i)).val * 2 ^ (i : ℕ) = x :=
  reg_of_bits (fun i ↦ β (ws i)) x hx fun i ↦ by
    have hlt : L.getD i.val 0 < 108 := by
      rw [← hwl i]
      exact (ws i).isLt
    have e : ws i = ⟨L.getD i.val 0, hlt⟩ := Fin.ext (hwl i)
    change β (ws i) = _
    rw [e]
    exact wire_val β s key S L hp ones ind x hf hi ho i.val (by rw [hL]; exact i.isLt) hlt

theorem c0W_L : ∀ i : Fin 23, (c0W i).val = c0L.getD i.val 0 := by decide
theorem loW_L : ∀ i : Fin 12, (loW i).val = loL.getD i.val 0 := by decide
theorem hiW_L : ∀ i : Fin 6, (hiW i).val = hiL.getD i.val 0 := by decide

theorem ite_val (b : Bool) : (if b = true then (1 : ZMod 2) else 0).val = b.toNat := by
  cases b <;> rfl

theorem zWin_unfold (U v : ℕ) : zWin U v = 0 + bitN U ((zSrc.getD v #[]).getD 0 0) * 2 ^ 0 + bitN U ((zSrc.getD v #[]).getD 1 0) * 2 ^ 1 + bitN U ((zSrc.getD v #[]).getD 2 0) * 2 ^ 2 + bitN U ((zSrc.getD v #[]).getD 3 0) * 2 ^ 3 + bitN U ((zSrc.getD v #[]).getD 4 0) * 2 ^ 4 + bitN U ((zSrc.getD v #[]).getD 5 0) * 2 ^ 5 + bitN U ((zSrc.getD v #[]).getD 6 0) * 2 ^ 6 + bitN U ((zSrc.getD v #[]).getD 7 0) * 2 ^ 7 + bitN U ((zSrc.getD v #[]).getD 8 0) * 2 ^ 8 + bitN U ((zSrc.getD v #[]).getD 9 0) * 2 ^ 9 + bitN U ((zSrc.getD v #[]).getD 10 0) * 2 ^ 10 + bitN U ((zSrc.getD v #[]).getD 11 0) * 2 ^ 11 + bitN U ((zSrc.getD v #[]).getD 12 0) * 2 ^ 12 + bitN U ((zSrc.getD v #[]).getD 13 0) * 2 ^ 13 + bitN U ((zSrc.getD v #[]).getD 14 0) * 2 ^ 14 + bitN U ((zSrc.getD v #[]).getD 15 0) * 2 ^ 15 := rfl

theorem zL_eq : zL = (List.range 16).map (· + 1) := by decide

/-! ## The readings -/

/-- **the six readings from the check of one case** (see the header) -/
theorem chkW_word (K h M : ℕ) (hM : M ≤ 256) (hc : chkW K h M = true) (y : ℕ)
    (hy : y / 2 ^ K = h) (hy25 : y < 2 ^ 25) :
    regV c0W (m2 y y) = wC0 (wordOf (absY y)) ∧
    zWire (m3b y y) = zWin (uLow (absY y)) (vOfC (absY y)) ∧
    regVal loW (m3b y y) = wLo (wordOf (absY y)) ∧
    regVal hiW (m3b y y) = wHi (wordOf (absY y)) ∧
    c2Wire (m3b y y) = wC2 (wordOf (absY y)) ∧
    2 * tl (m3b y y) = wC0f (wordOf (absY y)) := by
  unfold chkW at hc
  split at hc
  · cases hc
  · rename_i s0 s1 s3 hp
    obtain ⟨S0, S1, S3⟩ := hpre3_sound K h M hM s0 s1 s3 hp y 0 hy hy25
    rw [Nat.zero_add, Nat.mod_eq_of_lt hy25] at S0 S1 S3
    generalize hkey : y % 2 ^ K = key at S0 S1 S3
    have hones : (2 ^ (2 ^ K) - 1).testBit key = true := by
      rw [Nat.testBit_two_pow_sub_one, ← hkey]
      exact decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos K))
    generalize 2 ^ (2 ^ K) - 1 = ones at hc hones
    unfold chkS at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨p0, p1⟩, p3⟩, hcov⟩, hall⟩ := hc
    unfold pureOK at p0 p3
    simp only [List.all_append, Bool.and_eq_true] at p3
    obtain ⟨⟨⟨⟨pz, pt⟩, pl⟩, ph⟩, pc⟩ := p3
    -- the region of the key
    have hcov' := congrArg (fun t ↦ t.testBit key) (beq_iff_eq.mp hcov)
    rw [foldl_or_testBit (fun r : ℕ × ℕ × ℕ ↦ r.1), hones] at hcov'
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true] at hcov'
    obtain ⟨r, hr, hrk⟩ := hcov'
    -- the front-end register
    have hU : ∀ i < 24, (tw s0 i).testBit key = (uReg (absY y)).testBit i := fun i hi ↦ by
      have hp0 : (get7 s0.w i).2 = 0 :=
        beq_iff_eq.mp (List.all_eq_true.mp p0 i (List.mem_range.mpr hi))
      have e := S0 i (by omega) hp0
      rw [(inp_uy_bits y y).1 i hi] at e
      exact tbit_bz _ _ _ _ e.symm
    obtain ⟨hword, hv⟩ := region_sem ones (tw s0) key (absY y) hones hU r hr hrk
    have hreg := List.all_eq_true.mp hall r hr
    have hne : (r.1 == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      rw [h0, Nat.zero_testBit] at hrk
      cases hrk
    rw [hne, Bool.false_or] at hreg
    unfold regOK at hreg
    simp only [Bool.and_eq_true] at hreg
    obtain ⟨⟨⟨⟨⟨f0, ft⟩, fl⟩, fh⟩, fc⟩, fz⟩ := hreg
    rw [hword, hv]
    unfold zOK at fz
    -- the window bits
    have Z : ∀ k, (hk : k < 16) → (m3b y y ⟨k + 1, by omega⟩).val =
        bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD k 0) := fun k hk ↦ by
      have hz := List.all_eq_true.mp fz k (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨hs, hz⟩ := hz
      have h2 := congrArg (fun t ↦ t.testBit key) (beq_iff_eq.mp hz)
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hrk, Bool.true_and] at h2
      rw [hU ((zSrc.getD r.2.2 #[]).getD k 0) (by omega)] at h2
      have h3 := bxor_false _ _ h2
      have hpz : (get7 s3.w (k + 1)).2 = 0 := beq_iff_eq.mp (List.all_eq_true.mp pz (k + 1) (by
        rw [zL_eq]
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
      have e := S3 (k + 1) (by omega) hpz
      rw [getW_of_lt _ (by omega : k + 1 < 108)] at e
      rw [e, bitN_uLow _ _ hs]
      unfold tbit
      unfold tw at h3
      rw [h3, ite_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact reg_field c0W c0L rfl c0W_L (m2 y y) s1 key S1 p1 ones r.1 _ f0 hrk hones
        (Nat.mod_lt _ (by positivity))
    · rw [zWin_unfold]
      unfold zWire
      have z0 : (m3b y y (LP1ESpec.wq 1)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 0 0) := Z 0 (by omega)
      have z1 : (m3b y y (LP1ESpec.wq 2)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 1 0) := Z 1 (by omega)
      have z2 : (m3b y y (LP1ESpec.wq 3)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 2 0) := Z 2 (by omega)
      have z3 : (m3b y y (LP1ESpec.wq 4)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 3 0) := Z 3 (by omega)
      have z4 : (m3b y y (LP1ESpec.wq 5)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 4 0) := Z 4 (by omega)
      have z5 : (m3b y y (LP1ESpec.wq 6)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 5 0) := Z 5 (by omega)
      have z6 : (m3b y y (LP1ESpec.wq 7)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 6 0) := Z 6 (by omega)
      have z7 : (m3b y y (LP1ESpec.wq 8)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 7 0) := Z 7 (by omega)
      have z8 : (m3b y y (LP1ESpec.wq 9)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 8 0) := Z 8 (by omega)
      have z9 : (m3b y y (LP1ESpec.wq 10)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 9 0) := Z 9 (by omega)
      have z10 : (m3b y y (LP1ESpec.wq 11)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 10 0) := Z 10 (by omega)
      have z11 : (m3b y y (LP1ESpec.wq 12)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 11 0) := Z 11 (by omega)
      have z12 : (m3b y y (LP1ESpec.wq 13)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 12 0) := Z 12 (by omega)
      have z13 : (m3b y y (LP1ESpec.wq 14)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 13 0) := Z 13 (by omega)
      have z14 : (m3b y y (LP1ESpec.wq 15)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 14 0) := Z 14 (by omega)
      have z15 : (m3b y y (LP1ESpec.wq 16)).val = bitN (uLow (absY y)) ((zSrc.getD r.2.2 #[]).getD 15 0) := Z 15 (by omega)
      rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]
      norm_num
    · exact reg_field loW loL rfl loW_L (m3b y y) s3 key S3 pl ones r.1 _ fl hrk hones
        (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) (by decide))
    · exact reg_field hiW hiL rfl hiW_L (m3b y y) s3 key S3 ph ones r.1 _ fh hrk hones
        (Nat.mod_lt _ (by positivity))
    · unfold c2Wire wC2
      have c0 : m3b y y (LP1EProof.D.wq 70) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 0 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 0 (by decide) (by decide)
      have c1 : m3b y y (LP1EProof.D.wq 86) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 1 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 1 (by decide) (by decide)
      have c2 : m3b y y (LP1EProof.D.wq 85) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 2 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 2 (by decide) (by decide)
      have c3 : m3b y y (LP1EProof.D.wq 84) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 3 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 3 (by decide) (by decide)
      have c4 : m3b y y (LP1EProof.D.wq 63) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 4 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 4 (by decide) (by decide)
      have c5 : m3b y y (LP1EProof.D.wq 57) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 5 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 5 (by decide) (by decide)
      have c6 : m3b y y (LP1EProof.D.wq 69) = if (r.2.1 / 2 ^ 43 % 2 ^ 7).testBit 6 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 c2L pc ones r.1 _ fc hrk hones 6 (by decide) (by decide)
      rw [c0, c1, c2, c3, c4, c5, c6]
      simp only [ite_val, Nat.toNat_testBit]
      have hx : r.2.1 / 2 ^ 43 % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by positivity)
      generalize r.2.1 / 2 ^ 43 % 2 ^ 7 = X at hx ⊢
      omega
    · unfold tl wC0f
      have t0 : m3b y y (⟨75, by omega⟩ : Fin 108) = if (2 * (r.2.1 / 2 ^ 23 % 4)).testBit 0 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 tlL pt ones r.1 _ ft hrk hones 0 (by decide) (by decide)
      have t1 : m3b y y (⟨77, by omega⟩ : Fin 108) = if (2 * (r.2.1 / 2 ^ 23 % 4)).testBit 1 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 tlL pt ones r.1 _ ft hrk hones 1 (by decide) (by decide)
      have t2 : m3b y y (⟨82, by omega⟩ : Fin 108) = if (2 * (r.2.1 / 2 ^ 23 % 4)).testBit 2 then 1 else 0 :=
        wire_val (m3b y y) s3 key S3 tlL pt ones r.1 _ ft hrk hones 2 (by decide) (by decide)
      rw [t0, t1, t2]
      simp only [ite_val, Nat.toNat_testBit]
      have hx : r.2.1 / 2 ^ 23 % 4 < 4 := Nat.mod_lt _ (by omega)
      have e4 : r.2.1 / 2 ^ 23 % 2 ^ 2 = r.2.1 / 2 ^ 23 % 4 := rfl
      rw [e4]
      generalize r.2.1 / 2 ^ 23 % 4 = X at hx ⊢
      omega

end A2BTProof
