/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The hybrid check implies validity and the frame part of `full_run` for one case of the key.

* `tb_spec` — the truth table `tb n i` of variable `i` reads bit `i` of the key;
* `init_inv` — the initial hybrid state `hinit K h` describes `SimSt.init M (inp y b)` for every `y`
  with `y / 2^K = h` (key `u = y mod 2^K`) and every `b`;
* `final_extract` — a final hybrid state that passes `hfinal` gives `validG l outZero = true` and
  the output on all wires except 25–49;
* `hpipe_sound` — **if `hpipe K h M pre c0 rest = true` then for every `y` with `y / 2^K = h` and
  every `b` the run of `l = pre ++ b_add_C0 ++ rest` on `inp y b` is valid, wires 0–24 are restored
  and the work wires end 0.** Nothing is claimed about wires 25–49 (`b`).
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybStep
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.C0Bridge
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.Front

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec

/-! ## Truth tables of the key bits -/

theorem tb_lt : ∀ n i, tb n i < 2 ^ (2 ^ n)
  | 0, i => by simp [tb]
  | n + 1, i => by
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [tb]
      split_ifs with h
      · rw [Nat.shiftLeft_eq, hp, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
          (Nat.two_pow_pos _)
      · have ih := tb_lt n i
        apply Nat.or_lt_two_pow
        · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        · rw [Nat.shiftLeft_eq, hp, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

theorem tb_spec : ∀ n i u, i < n → u < 2 ^ n → (tb n i).testBit u = u.testBit i
  | 0, i, u, hi, _ => by omega
  | n + 1, i, u, hi, hu => by
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [tb]
      split_ifs with h
      · subst h
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq]
        by_cases hge : 2 ^ i ≤ u
        · have e : u / 2 ^ i = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [e]
          simp only [ge_iff_le, hge, decide_true, Bool.true_and]
          have : u - 2 ^ i < 2 ^ i := by omega
          simp [this]
        · have e : u / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          rw [e]
          simp [hge]
      · have hin : i < n := by omega
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hge : 2 ^ n ≤ u
        · have h1 : (tb n i).testBit u = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (tb_lt n i)
              (Nat.pow_le_pow_right (by omega) hge))
          have e : (u - 2 ^ n).testBit i = u.testBit i := by
            conv_rhs => rw [show u = 2 ^ n + (u - 2 ^ n) by omega]
            rw [Nat.testBit_two_pow_add_gt hin]
          rw [h1, tb_spec n i (u - 2 ^ n) hin (by omega), e]
          simp [hge]
        · rw [tb_spec n i u hin (by omega)]
          simp [hge]

/-! ## The zero tries and the initial wire trie -/

theorem get0_zt (i : ℕ) : get0 zt0 i = fz := rfl
theorem get1_zt (i : ℕ) : get1 zt1 i = fz := by
  unfold get1 zt1
  cases Nat.ble 1 i <;> simp only [Bool.cond_true, Bool.cond_false, get0_zt]
theorem get2_zt (i : ℕ) : get2 zt2 i = fz := by
  unfold get2 zt2
  cases Nat.ble 2 i <;> simp only [Bool.cond_true, Bool.cond_false, get1_zt]
theorem get3_zt (i : ℕ) : get3 zt3 i = fz := by
  unfold get3 zt3
  cases Nat.ble 4 i <;> simp only [Bool.cond_true, Bool.cond_false, get2_zt]
theorem get4_zt (i : ℕ) : get4 zt4 i = fz := by
  unfold get4 zt4
  cases Nat.ble 8 i <;> simp only [Bool.cond_true, Bool.cond_false, get3_zt]
theorem get5_zt (i : ℕ) : get5 zt5 i = fz := by
  unfold get5 zt5
  cases Nat.ble 16 i <;> simp only [Bool.cond_true, Bool.cond_false, get4_zt]
theorem get6_zt (i : ℕ) : get6 zt6 i = fz := by
  unfold get6 zt6
  cases Nat.ble 32 i <;> simp only [Bool.cond_true, Bool.cond_false, get5_zt]
theorem get7_zt (i : ℕ) : get7 zt7 i = fz := by
  unfold get7 zt7
  cases Nat.ble 64 i <;> simp only [Bool.cond_true, Bool.cond_false, get6_zt]
theorem get8_zt (i : ℕ) : get8 zt8 i = fz := by
  unfold get8 zt8
  cases Nat.ble 128 i <;> simp only [Bool.cond_true, Bool.cond_false, get7_zt]

theorem fold_set7 (g : ℕ → Form) (off : ℕ) : ∀ (n : ℕ) (t0 : T7) (w : ℕ), off + n ≤ 128 → w < 128 →
    get7 ((List.range n).foldl (fun t i ↦ set7 t (off + i) (g i)) t0) w =
      if off ≤ w ∧ w < off + n then g (w - off) else get7 t0 w
  | 0, t0, w, _, _ => by simp
  | n + 1, t0, w, hn, hw => by
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [get7_set7 _ _ _ _ (by omega) hw, fold_set7 g off n t0 w (by omega) hw]
      by_cases e : w = off + n
      · rw [if_pos e, if_pos (by omega)]
        have : w - off = n := by omega
        rw [this]
      · rw [if_neg e]
        by_cases c : off ≤ w ∧ w < off + n
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]

theorem hinit_w (K h w : ℕ) (hw : w < 128) :
    get7 (hinit K h).w w =
      if w < 25 then cform K h w else if w < 50 then (0, 2 ^ (w - 25)) else fz := by
  simp only [hinit]
  rw [fold_set7 (fun i ↦ ((0, 2 ^ i) : Form)) 25 25 _ w (by omega) hw,
    fold_set7 (fun i ↦ cform K h i) 0 25 _ w (by omega) hw, get7_zt]
  by_cases h1 : w < 25
  · rw [if_neg (by omega), if_pos (by omega), if_pos h1, Nat.sub_zero]
  · by_cases h2 : w < 50
    · rw [if_pos (by omega), if_neg h1, if_pos h2]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]

/-! ## Values of the code forms -/

theorem cform_wf (K h i : ℕ) : (cform K h i).2 = 0 := by
  unfold cform
  split_ifs <;> rfl

theorem cform_val (K h y : ℕ) (hy : y / 2 ^ K = h) (i : ℕ) (V : ℕ → ZMod 2) (n : ℕ) :
    evF (y % 2 ^ K) V n (cform K h i) = bz y i := by
  unfold cform
  split_ifs with h1 h2
  · simp only [evF, sev_zero, add_zero, tbit]
    rw [tb_spec K i _ h1 (Nat.mod_lt _ (Nat.two_pow_pos K)), Nat.testBit_mod_two_pow, bz_testBit]
    simp [h1]
  · have ht : y.testBit i = true := by
      rw [← hy, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)] at h2
      exact h2
    simp only [evF, sev_zero, add_zero, tbit]
    rw [Nat.testBit_two_pow_sub_one, bz_testBit, ht]
    simp [Nat.mod_lt _ (Nat.two_pow_pos K)]
  · have ht : y.testBit i = false := by
      rw [← hy, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)] at h2
      simpa using h2
    rw [evF_fz, bz_testBit, ht]
    rfl

theorem feq_eq {f g : Form} (h : feq f g = true) : f = g := by
  simp only [feq, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1 h.2

/-! ## The initial state -/

theorem init_res (M v : ℕ) (β : BitAssignment 108) : (SimSt.init M β).res.getD v 0 = 0 := by
  simp only [SimSt.init, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem init_inv (K h M y b : ℕ) (hy : y / 2 ^ K = h) :
    Inv (y % 2 ^ K) (fun i ↦ bz b i) M (hinit K h) (SimSt.init M (inp y b)) := by
  have hT : (hinit K h).T = [] := rfl
  refine ⟨fun i ↦ bz b i, fun _ _ ↦ rfl, by rw [hT]; trivial, init_sized M _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [init_bits, getW_of_lt _ hw, hinit_w K h w (by omega), hT]
    by_cases h1 : w < 25
    · rw [if_pos h1, cform_val K h y hy, inp_lo y b h1]
    · by_cases h2 : w < 50
      · obtain ⟨i, rfl⟩ : ∃ i, w = 25 + i := ⟨w - 25, by omega⟩
        rw [if_neg h1, if_pos h2, inp_mid y b (by omega), Nat.add_sub_cancel_left]
        simp only [evF, tbit_zero, zero_add, sev_pow, List.length_nil, Nat.add_zero]
        rw [if_pos (by omega)]
      · rw [if_neg h1, if_neg h2, evF_fz, inp_hi y b (by omega)]
  · intro w hw
    rw [hinit_w K h w hw, hT]
    by_cases h1 : w < 25
    · rw [if_pos h1, cform_wf]
      exact two_pow_pos' _
    · by_cases h2 : w < 50
      · rw [if_neg h1, if_pos h2]
        exact Nat.pow_lt_pow_right (by omega) (by simp; omega)
      · rw [if_neg h1, if_neg h2]
        exact two_pow_pos' _
  · intro v _
    rw [init_wrt]
    exact (Nat.zero_testBit v).symm
  · intro v _
    rw [init_res]
    change _ = evF _ _ _ (get8 zt8 v)
    rw [get8_zt, evF_fz]
  · intro v _
    change (get8 zt8 v).2 < _
    rw [get8_zt]
    exact two_pow_pos' _

/-! ## The final state -/

theorem final_extract (K h M : ℕ) (hf : HS) (l : List GInstr) (y b : ℕ) (bv : ℕ → ZMod 2)
    (hy : y / 2 ^ K = h) (hM : varBound l = M)
    (hI : Inv (y % 2 ^ K) bv M hf (simG l (inp y b))) (hfin : hfinal K h M hf = true) :
    validG l outZero (inp y b) = true ∧
      ∀ w : Fin 108, (w.val < 25 ∨ 50 ≤ w.val) → runG l (inp y b) w = inp y b w := by
  obtain ⟨V, _, _, hsz, hok, hW, _, _, hR, _⟩ := hI
  unfold hfinal at hfin
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hfin
  obtain ⟨⟨h1, h2⟩, h3⟩ := hfin
  refine ⟨?_, ?_⟩
  · simp only [validG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨hok, fun v hv ↦ ?_⟩
    have hvM : v < M := hM ▸ lt_varBound_hmr hv
    rw [hR v hvM, fisz_eq (h1 v hvM), evF_fz]
    rfl
  · intro w hw
    obtain ⟨w, hw108⟩ := w
    replace hw : w < 25 ∨ 50 ≤ w := hw
    change (simG l (inp y b)).bits (n := 108) ⟨w, hw108⟩ = _
    refine Eq.trans (getW_of_lt _ hw108).symm ?_
    rw [hW w hw108]
    rcases hw with hw | hw
    · rw [feq_eq (h2 w hw), cform_val K h y hy, inp_lo y b hw]
    · have := h3 (w - 50) (by omega)
      rw [show 50 + (w - 50) = w by omega] at this
      rw [fisz_eq this, evF_fz, inp_hi y b hw]

/-! ## Replacing a wire that is known to be 0 -/

theorem inv_clean {u : ℕ} {bv : ℕ → ZMod 2} {M : ℕ} {h : HS} {s : SimSt} (hi : Inv u bv M h s)
    (t : ℕ) (ht : t < 108) (hz : getW (s.bits (n := 108)) t = 0) :
    Inv u bv M { h with w := set7 h.w t fz } s := by
  obtain ⟨V, hb, hVS, hsz, hok, hW, hWf, hwr, hR, hRf⟩ := hi
  refine ⟨V, hb, hVS, hsz, hok, ?_, wf_set7 hWf (by omega) (two_pow_pos' _), hwr, hR, hRf⟩
  intro w hw
  change _ = evF u V _ (get7 (set7 h.w t fz) w)
  rw [get7_set7 _ _ _ _ (by omega) (by omega)]
  split_ifs with e
  · subst e
    rw [hz, evF_fz]
  · exact hW w hw

theorem inv_zero {u : ℕ} {bv : ℕ → ZMod 2} {M : ℕ} {h : HS} {s : SimSt} (hi : Inv u bv M h s)
    (t : ℕ) (ht : t < 108) (hz : fisz (get7 h.w t) = true) : getW (s.bits (n := 108)) t = 0 := by
  obtain ⟨V, _, _, _, _, hW, _⟩ := hi
  rw [hW t ht, fisz_eq hz, evF_fz]

/-! ## The whole check -/

theorem tbit_ones (K u : ℕ) (hu : u < 2 ^ K) : tbit (2 ^ (2 ^ K) - 1) u = 1 := by
  unfold tbit
  rw [Nat.testBit_two_pow_sub_one]
  simp [hu]

/-- **soundness of the whole check for one case** (see the header) -/
theorem hpipe_sound (K h M : ℕ) (pre c0 rest : List (List GInstr)) (l : List GInstr)
    (hl : l = pre.flatten ++ (G5P1Spec.Data.bAddC0 ++ rest.flatten))
    (hc0 : c0.flatten = G5P1Spec.Data.bAddC0) (hM : varBound l = M) (hM' : M ≤ 256)
    (hp : hpipe K h M pre c0 rest = true) (y b : ℕ) (hy : y / 2 ^ K = h) :
    validG l outZero (inp y b) = true ∧
      ∀ w : Fin 108, (w.val < 25 ∨ 50 ≤ w.val) → runG l (inp y b) w = inp y b w := by
  have hones := tbit_ones K (y % 2 ^ K) (Nat.mod_lt _ (Nat.two_pow_pos K))
  have I0 := init_inv K h M y b hy
  unfold hpipe at hp
  split at hp
  · cases hp
  · rename_i s1 e1
    rw [Bool.and_eq_true] at hp
    obtain ⟨hscr, hp⟩ := hp
    simp only [Bool.and_eq_true] at hscr
    obtain ⟨⟨⟨⟨⟨z51, z52⟩, z53⟩, z101⟩, z106⟩, z107⟩ := hscr
    split at hp
    · cases hp
    · rename_i s2 e2
      split at hp
      · cases hp
      · rename_i s3 e3
        have I1 := hruns_sound _ _ _ M hM' hones pre _ s1 _ e1 I0
        have I2 := hruns_sound _ _ _ M hM' hones c0 _ s2 _ e2 I1
        have hsz1 : (pre.flatten.foldl SimSt.step (SimSt.init M (inp y b))).st.size = 108 :=
          I1.choose_spec.2.2.1.1
        have hb2 : (c0.flatten.foldl SimSt.step
            (pre.flatten.foldl SimSt.step (SimSt.init M (inp y b)))).bits (n := 108) =
            brun G5P1Spec.Data.bAddC0
              ((pre.flatten.foldl SimSt.step (SimSt.init M (inp y b))).bits (n := 108)) := by
          rw [fold_bits hsz1, hc0]
        obtain ⟨c102, c107⟩ := c0_clean
          ((pre.flatten.foldl SimSt.step (SimSt.init M (inp y b))).bits (n := 108)) (by
            intro w hw
            refine Eq.trans (getW_of_lt _ w.isLt).symm ?_
            rcases hw with hw | hw | hw | hw | hw | hw <;> rw [hw]
            · exact inv_zero I1 51 (by omega) z51
            · exact inv_zero I1 52 (by omega) z52
            · exact inv_zero I1 53 (by omega) z53
            · exact inv_zero I1 101 (by omega) z101
            · exact inv_zero I1 106 (by omega) z106
            · exact inv_zero I1 107 (by omega) z107)
        rw [← hb2] at c102 c107
        have I2' := inv_clean (inv_clean I2 102 (by omega) c102) 107 (by omega) c107
        have I3 := hruns_sound _ _ _ M hM' hones rest _ s3 _ e3 I2'
        have hsim : simG l (inp y b) = rest.flatten.foldl SimSt.step (c0.flatten.foldl SimSt.step
            (pre.flatten.foldl SimSt.step (SimSt.init M (inp y b)))) := by
          subst hl
          unfold simG
          rw [hM, List.foldl_append, List.foldl_append, hc0]
        rw [← hsim] at I3
        exact final_extract K h M s3 l y b _ hy hM I3 hp

end A2BTProof
