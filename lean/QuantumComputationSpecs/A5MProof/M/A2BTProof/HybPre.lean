/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The hybrid run of the body up to `horner_outer_fwd`, and what its truth tables mean.

* `hpre K h M` — the hybrid run (`Hyb.lean`) of `b_add_Y · frontend_U_fwd · gap`, then walk_load,
  then `b_add_C0`, wires 102 and 107 replaced by 0, then `S2`, for the case `h` of the code bits `K
  ..< 25`; returns the hybrid states after the front end (`s0`), before `b_add_C0` (`s1`) and before
  `horner_outer_fwd` (`s4`).
* `hpre_sound` — if `hpre K h M = some (s0, s1, s4)` then for every code `y` of the case and every
  `b`: a wire whose form in `s0` (`s1`, `s4`) is a pure truth table has, in the state `inp (uy y) _`
  (`m2`, `m4` of `Additive.lean`), the value of that truth table at the key `y % 2^K`.
* `inp_uy_bits` — after the front end wires 0–23 hold `uReg |Y|` and wire 24 the sign (from the
  proved `front_run`), so the truth tables of `s0` on wires 0–23 are the bits of the model's `U` and
  flag as functions of the code.

Together with `B0Reduce.body_b0_of_eval` this turns the statement `body_b0` into a statement
about truth tables of the C0 wires (state `m2`) and of the form / guard wires (state `m4`).
Measured: one case with `K = 18` costs 6.8 s of kernel time and 4.44 GB.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybMain
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.B0Reduce

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec

/-- the hybrid states after the front end, before `b_add_C0` and before `horner_outer_fwd`, for the
case `h` -/
def hpre (K h M : ℕ) : Option (HS × HS × HS) :=
  match hruns (2 ^ (2 ^ K) - 1) M
      [G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00, G5P2Spec.Data.gap0_00] (hinit K h) with
  | none => none
  | some s0 =>
      match hruns (2 ^ (2 ^ K) - 1) M (ch1.drop 2) s0 with
      | none => none
      | some s1 =>
          match hruns (2 ^ (2 ^ K) - 1) M chunksC0 s1 with
          | none => none
          | some s2 =>
              match hruns (2 ^ (2 ^ K) - 1) M ch2
                  { s2 with w := set7 (set7 s2.w 102 fz) 107 fz } with
              | none => none
              | some s4 => some (s0, s1, s4)

theorem evF_pure (u : ℕ) (V : ℕ → ZMod 2) (n : ℕ) (f : Form) (hf : f.2 = 0) :
    evF u V n f = tbit f.1 u := by
  unfold evF
  rw [hf, sev_zero, add_zero]

theorem wl_ch : G5P2Spec.walkLoad = (ch1.drop 2).flatten := by
  simp only [ch1, List.drop_succ_cons, List.drop_zero, G5P2Spec.walkLoad, G5P2Spec.Data.walkLoad0,
    G5P2Spec.Data.walkLoad1, G5P2Spec.Data.walkLoad2, G5P2Spec.Data.walkLoad3, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

/-- the state before `b_add_C0` is walk_load applied to the front-end register `uy y` -/
theorem m2_front (y c : ℕ) (hy : y < 2 ^ 25) :
    m2 y c = brun G5P2Spec.walkLoad (inp (uy y) c) := by
  change brun (seg2 ++ G5P2Spec.walkLoad) (inp y c) = _
  rw [brun_append, front_run hy]

/-- **meaning of the truth tables of `hpre`** (see the header) -/
theorem hpre_sound (K h M : ℕ) (hM : M ≤ 256) (s0 s1 s4 : HS)
    (hp : hpre K h M = some (s0, s1, s4)) (y b : ℕ) (hy : y / 2 ^ K = h) (hy25 : y < 2 ^ 25) :
    (∀ w < 108, (get7 s0.w w).2 = 0 →
      getW (inp (uy y) ((b + y) % 2 ^ 25)) w = tbit (get7 s0.w w).1 (y % 2 ^ K)) ∧
    (∀ w < 108, (get7 s1.w w).2 = 0 →
      getW (m2 y ((b + y) % 2 ^ 25)) w = tbit (get7 s1.w w).1 (y % 2 ^ K)) ∧
    (∀ w < 108, (get7 s4.w w).2 = 0 →
      getW (m4 y ((b + y) % 2 ^ 25)) w = tbit (get7 s4.w w).1 (y % 2 ^ K)) := by
  have hones := tbit_ones K (y % 2 ^ K) (Nat.mod_lt _ (Nat.two_pow_pos K))
  have I0 := init_inv K h M y b hy
  unfold hpre at hp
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
          have I3 := hruns_sound _ _ _ M hM hones ch2 _ t4 _ e3 I2'
          have hb4 : (ch2.flatten.foldl SimSt.step (chunksC0.flatten.foldl SimSt.step
              ((ch1.drop 2).flatten.foldl SimSt.step
                ([G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00,
                  G5P2Spec.Data.gap0_00].flatten.foldl SimSt.step
                    (SimSt.init M (inp y b)))))).bits (n := 108) = m4 y ((b + y) % 2 ^ 25) := by
            rw [fold_bits I2.choose_spec.2.2.1.1, hb2, ← S2_ch]
            rfl
          obtain ⟨Va, -, -, -, -, hWa, -⟩ := Ia
          obtain ⟨V1, -, -, -, -, hW1, -⟩ := I1
          obtain ⟨V4, -, -, -, -, hW4, -⟩ := I3
          refine ⟨fun w hw hf ↦ ?_, fun w hw hf ↦ ?_, fun w hw hf ↦ ?_⟩
          · rw [← hba, hWa w hw, evF_pure _ _ _ _ hf]
          · rw [← hb1, hW1 w hw, evF_pure _ _ _ _ hf]
          · rw [← hb4, hW4 w hw, evF_pure _ _ _ _ hf]

/-- the front-end register on the wires: wires 0–23 hold `uReg |Y|` (bit 23 = flag), wire 24 the
sign bit of the code -/
theorem inp_uy_bits (y c : ℕ) :
    (∀ i < 24, getW (inp (uy y) c) i = bz (G4BrSpec.uReg (LP2Spec.M40.absY y)) i) ∧
      getW (inp (uy y) c) 24 = bz y 24 := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [getW_of_lt _ (by omega : i < 108), inp_lo (uy y) c (by omega : i < 25), bz_uy_lo y hi]
  · rw [getW_of_lt _ (by omega : 24 < 108), inp_lo (uy y) c (by omega : 24 < 25), bz_uy_24]

end A2BTProof
