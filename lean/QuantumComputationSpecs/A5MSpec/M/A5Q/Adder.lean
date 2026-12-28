/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The ripple-carry adder `b += t` of the general table circuit: correctness and gate count.
-/
/-
a Gidney-style ripple-carry adder `|y⟩|b⟩ ↦ |y⟩|(b + y) mod 2^k⟩` for
every width `k ≥ 1`, built from temporary ANDs (`andCompute`, 4 `T`) and measurement-based AND
uncompute (`andUncompute`, 0 `T`), proved as a `RealizesCleanSubroutine` in the shape of the
arcsin specification (data register = `k` wires of `b` followed by `k` wires of `y`, ancillas =
`k - 1` carry wires), with `T` count `4 (k - 1)` and `TOFF` count `0`.

The section `M0` reproduces the M0 toy lemmas (`lean/g2b_survey/G2bToy.lean`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.A5Q.Sound

@[expose] public section

open Operator Matrix QuantumComputation.Specs

set_option linter.unusedSimpArgs false

namespace A5Q.Lk

variable {n : ℕ}

/-! ## M0: embedding a permutation unitary through a register -/

section M0

variable {k : ℕ}

/-- Lift a local basis permutation through a register; environment bits are untouched. -/
noncomputable def liftPerm (r : QRegister k n) (σ : Equiv.Perm (Fin (2 ^ k))) :
    Equiv.Perm (Fin (2 ^ n)) :=
  r.basisSplitEquiv.trans ((Equiv.prodCongr σ (Equiv.refl _)).trans r.basisSplitEquiv.symm)

theorem embedMatrix_permMatrix (r : QRegister k n) (σ : Equiv.Perm (Fin (2 ^ k))) :
    r.embedMatrix (σ.permMatrix ℂ) = (liftPerm r σ).permMatrix ℂ := by
  ext i j
  rw [QRegister.embedMatrix_apply]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, liftPerm, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl]
  by_cases h : r.basisSplitEquiv.symm (Prod.map σ id (r.basisSplitEquiv i)) = j
  · simp only [h, ite_true]
    rw [Equiv.symm_apply_eq] at h
    simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, id_eq,
      QRegister.basisSplitEquiv_apply_fst] at h
    simp [h.1, h.2]
  · simp only [h, ite_false]
    rw [Equiv.symm_apply_eq] at h
    simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, id_eq,
      QRegister.basisSplitEquiv_apply_fst] at h
    by_cases h1 : σ (r.extractIndex i) = r.extractIndex j
    · have h2 : ¬ (r.basisSplitEquiv i).2 = (r.basisSplitEquiv j).2 := fun h2 ↦ h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

theorem liftPerm_inv (r : QRegister k n) (σ : Equiv.Perm (Fin (2 ^ k))) :
    liftPerm r σ⁻¹ = (liftPerm r σ)⁻¹ := by
  ext x
  simp [liftPerm, Equiv.Perm.inv_def]

theorem embedUnitary_permutationUnitary (r : QRegister k n) (σ : Equiv.Perm (Fin (2 ^ k))) :
    r.embedUnitary (permutationUnitary σ) = permutationUnitary (liftPerm r σ) := by
  apply Subtype.ext
  simp only [QRegister.embedUnitary_val, permutationUnitary]
  rw [embedMatrix_permMatrix, liftPerm_inv]

theorem liftPerm_apply (r : QRegister k n) (σ : Equiv.Perm (Fin (2 ^ k))) (x : Fin (2 ^ n)) :
    liftPerm r σ x = r.replaceIndex x (σ (r.extractIndex x)) := rfl

end M0

/-! ## Bit-level helper lemmas -/

theorem cnot_at_t {c t : Wire n} (h : c ≠ t) (β : BitAssignment n) :
    cnotPerm c t β t = β t + β c := by
  rw [cnotPerm_apply_of_ne h, Function.update_self]

theorem cnot_at_ne {c t w : Wire n} (h : w ≠ t) (β : BitAssignment n) :
    cnotPerm c t β w = β w := by
  by_cases hct : c ≠ t
  · rw [cnotPerm_apply_of_ne hct, Function.update_of_ne h]
  · rw [cnotPerm_apply_of_eq hct]

theorem toff_at_a {c₁ c₂ a : Wire n} (h : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a) (β : BitAssignment n) :
    toffPerm c₁ c₂ a β a = β a + β c₁ * β c₂ := by
  rw [toffPerm_apply_of_ne h, Function.update_self]

theorem toff_at_ne {c₁ c₂ a w : Wire n} (h : w ≠ a) (β : BitAssignment n) :
    toffPerm c₁ c₂ a β w = β w := by
  by_cases hd : c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₂ ≠ a
  · rw [toffPerm_apply_of_ne hd, Function.update_of_ne h]
  · rw [toffPerm_apply_of_not hd]

/-! ## Little-endian values -/

/-- Little-endian value of the first `m` bits of `f`. -/
def bval (f : ℕ → ZMod 2) (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (f j).val * 2 ^ j

theorem bval_congr {f g : ℕ → ZMod 2} {m : ℕ} (h : ∀ j, j < m → f j = g j) :
    bval f m = bval g m :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

theorem bval_succ (f : ℕ → ZMod 2) (m : ℕ) :
    bval f (m + 1) = (f 0).val + 2 * bval (fun j ↦ f (j + 1)) m := by
  rw [bval, bval, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem bval_add (f : ℕ → ZMod 2) (m l : ℕ) :
    bval f (m + l) = bval f m + 2 ^ m * bval (fun j ↦ f (m + j)) l := by
  rw [bval, bval, bval, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem bval_lt (f : ℕ → ZMod 2) (m : ℕ) : bval f m < 2 ^ m := by
  induction m with
  | zero => simp [bval]
  | succ m ih =>
    simp only [bval] at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : (f m).val ≤ 1 := by have := ZMod.val_lt (f m); omega
    have h2 : (f m).val * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ h1
    omega

theorem ripple_arith (s Tr Ar P : ℕ) (hP : 0 < P) :
    s % 2 + 2 * ((Tr + Ar + s / 2) % P) = (s + 2 * Tr + 2 * Ar) % (2 * P) := by
  have h := Nat.mod_add_div (Tr + Ar + s / 2) P
  have h2 := Nat.mod_add_div s 2
  have hlt1 := Nat.mod_lt (Tr + Ar + s / 2) hP
  have h1 : s + 2 * Tr + 2 * Ar =
      (s % 2 + 2 * ((Tr + Ar + s / 2) % P)) + 2 * P * ((Tr + Ar + s / 2) / P) := by
    rw [mul_assoc]
    omega
  have hlt : s % 2 + 2 * ((Tr + Ar + s / 2) % P) < 2 * P := by omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## The adder -/

/-- Distinctness of the wires used by the `k`-bit adder: `a` (addend `y`), `t` (target `b`),
`c` (carries `c 1, …, c (k-1)`). -/
structure Layout (a t c : ℕ → Wire n) (k : ℕ) : Prop where
  at_ : ∀ i j, i < k → j < k → a i ≠ t j
  ac : ∀ i j, i < k → 1 ≤ j → j < k → a i ≠ c j
  tc : ∀ i j, i < k → 1 ≤ j → j < k → t i ≠ c j
  aa : ∀ i j, i < k → j < k → i ≠ j → a i ≠ a j
  tt : ∀ i j, i < k → j < k → i ≠ j → t i ≠ t j
  cc : ∀ i j, 1 ≤ i → i < k → 1 ≤ j → j < k → i ≠ j → c i ≠ c j

section Adder

variable (a t c : ℕ → Wire n)

/-- Forward half of a ripple step at position `i` (carry-in `c i`, carry-out `c (i+1)`). -/
def preB (i : ℕ) : RProg n :=
  .seq (.cnot (c i) (a i)) (.seq (.cnot (c i) (t i))
    (.seq (.andC (a i) (t i) (c (i + 1))) (.cnot (c i) (c (i + 1)))))

/-- Backward half of a ripple step at position `i`: erase the carry by measurement, restore `a i`,
write the sum bit into `t i`. -/
def postB (i : ℕ) : RProg n :=
  .seq (.cnot (c i) (c (i + 1))) (.seq (.andU (a i) (t i) (c (i + 1)))
    (.seq (.cnot (c i) (a i)) (.cnot (a i) (t i))))

/-- Carry-in ripple adder on positions `i, …, i + m` with carry-in wire `c i`. -/
def cadd : ℕ → ℕ → RProg n
  | 0, i => .seq (.cnot (a i) (t i)) (.cnot (c i) (t i))
  | m + 1, i => .seq (preB a t c i) (.seq (cadd m (i + 1)) (postB a t c i))

/-- The `k`-bit adder `t += a (mod 2^k)`. -/
def adder : ℕ → RProg n
  | 0 => .skip
  | 1 => .cnot (a 0) (t 0)
  | k + 2 => .seq (.andC (a 0) (t 0) (c 1))
      (.seq (cadd a t c k 1) (.seq (.andU (a 0) (t 0) (c 1)) (.cnot (a 0) (t 0))))

end Adder

theorem preB_frame {a t c : ℕ → Wire n} {i : ℕ} {w : Wire n} (h1 : w ≠ a i) (h2 : w ≠ t i)
    (h3 : w ≠ c (i + 1)) (β : BitAssignment n) : (preB a t c i).perm β w = β w := by
  simp only [preB, RProg.perm, Equiv.trans_apply, cnot_at_ne h1, cnot_at_ne h2, cnot_at_ne h3,
    toff_at_ne h3]

theorem postB_frame {a t c : ℕ → Wire n} {i : ℕ} {w : Wire n} (h1 : w ≠ c (i + 1))
    (h2 : w ≠ a i) (h3 : w ≠ t i) (β : BitAssignment n) : (postB a t c i).perm β w = β w := by
  simp only [postB, RProg.perm, Equiv.trans_apply, cnot_at_ne h1, cnot_at_ne h2, cnot_at_ne h3,
    toff_at_ne h1]

theorem z2_val3 : ∀ x y z : ZMod 2, (x + y + z).val = (x.val + y.val + z.val) % 2 := by decide

/-- Classical correctness of the carry-in ripple adder, by induction on the width. -/
theorem cadd_spec {a t c : ℕ → Wire n} {k : ℕ} (L : Layout a t c k) (m : ℕ) :
    ∀ i, 1 ≤ i → i + m < k → ∀ β : BitAssignment n,
      (∀ j, 1 ≤ j → j ≤ m → β (c (i + j)) = 0) →
      (cadd a t c m i).Valid β ∧
      (∀ w, (∀ j, j ≤ m → w ≠ t (i + j)) → (cadd a t c m i).perm β w = β w) ∧
      bval (fun j ↦ (cadd a t c m i).perm β (t (i + j))) (m + 1) =
        (bval (fun j ↦ β (t (i + j))) (m + 1) + bval (fun j ↦ β (a (i + j))) (m + 1) +
          (β (c i)).val) % 2 ^ (m + 1) := by
  induction m with
  | zero =>
    intro i hi hik β _
    have h1 : a i ≠ t i := L.at_ i i (by omega) (by omega)
    have h2 : c i ≠ t i := (L.tc i i (by omega) hi (by omega)).symm
    have hval : (cadd a t c 0 i).perm β (t i) = β (t i) + β (a i) + β (c i) := by
      simp only [cadd, RProg.perm, Equiv.trans_apply, cnot_at_t h1, cnot_at_t h2, cnot_at_ne h2]
    refine ⟨by simp only [cadd, RProg.Valid, and_self], ?_, ?_⟩
    · intro w hw
      have hw0 : w ≠ t i := by simpa using hw 0 le_rfl
      simp only [cadd, RProg.perm, Equiv.trans_apply, cnot_at_ne hw0]
    · simp only [bval, zero_add, Finset.sum_range_one, pow_zero, mul_one, add_zero, pow_one]
      rw [hval, z2_val3]
  | succ m ih =>
    intro i hi hik β hβ
    have hk1 : i < k := by omega
    have hk2 : i + 1 < k := by omega
    have hai_ti : a i ≠ t i := L.at_ i i hk1 hk1
    have hai_ci : a i ≠ c i := L.ac i i hk1 hi hk1
    have hai_c1 : a i ≠ c (i + 1) := L.ac i (i + 1) hk1 (by omega) hk2
    have hti_ci : t i ≠ c i := L.tc i i hk1 hi hk1
    have hti_c1 : t i ≠ c (i + 1) := L.tc i (i + 1) hk1 (by omega) hk2
    have hci_c1 : c i ≠ c (i + 1) := L.cc i (i + 1) hi hk1 (by omega) hk2 (by omega)
    have hc1 : β (c (i + 1)) = 0 := hβ 1 le_rfl (by omega)
    have hd : a i ≠ t i ∧ a i ≠ c (i + 1) ∧ t i ≠ c (i + 1) := ⟨hai_ti, hai_c1, hti_c1⟩
    -- the forward half
    have v1a : (preB a t c i).perm β (a i) = β (a i) + β (c i) := by
      simp only [preB, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne, toff_at_a hd,
        toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm, hai_ci.symm,
        hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq, not_false_eq_true]
    have v1t : (preB a t c i).perm β (t i) = β (t i) + β (c i) := by
      simp only [preB, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne, toff_at_a hd,
        toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm, hai_ci.symm,
        hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq, not_false_eq_true]
    have v1c : (preB a t c i).perm β (c (i + 1)) =
        β (c (i + 1)) + (β (a i) + β (c i)) * (β (t i) + β (c i)) + β (c i) := by
      simp only [preB, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne, toff_at_a hd,
        toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm, hai_ci.symm,
        hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq, not_false_eq_true]
    have v1ci : (preB a t c i).perm β (c i) = β (c i) :=
      preB_frame hai_ci.symm hti_ci.symm hci_c1 β
    have hVpre : (preB a t c i).Valid β := by
      simp only [preB, RProg.Valid, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne,
        toff_at_a hd, toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm,
        hai_ci.symm, hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq,
        not_false_eq_true, hc1, true_and, and_true]
    have hcl : ∀ j, 1 ≤ j → j ≤ m → (preB a t c i).perm β (c (i + 1 + j)) = 0 := by
      intro j hj1 hjm
      have e1 : c (i + 1 + j) ≠ a i := (L.ac i (i + 1 + j) hk1 (by omega) (by omega)).symm
      have e2 : c (i + 1 + j) ≠ t i := (L.tc i (i + 1 + j) hk1 (by omega) (by omega)).symm
      have e3 : c (i + 1 + j) ≠ c (i + 1) :=
        L.cc (i + 1 + j) (i + 1) (by omega) (by omega) (by omega) hk2 (by omega)
      rw [preB_frame e1 e2 e3]
      have := hβ (j + 1) (by omega) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    have v1tj : ∀ j, j < m + 1 → (preB a t c i).perm β (t (i + 1 + j)) = β (t (i + 1 + j)) := by
      intro j hj
      exact preB_frame (L.at_ i (i + 1 + j) hk1 (by omega)).symm
        (L.tt (i + 1 + j) i (by omega) hk1 (by omega))
        (L.tc (i + 1 + j) (i + 1) (by omega) (by omega) hk2) β
    have v1aj : ∀ j, j < m + 1 → (preB a t c i).perm β (a (i + 1 + j)) = β (a (i + 1 + j)) := by
      intro j hj
      exact preB_frame (L.aa (i + 1 + j) i (by omega) hk1 (by omega))
        (L.at_ (i + 1 + j) i (by omega) hk1)
        (L.ac (i + 1 + j) (i + 1) (by omega) (by omega) hk2) β
    have v1w : ∀ w, w ≠ a i → w ≠ t i → w ≠ c (i + 1) → (preB a t c i).perm β w = β w :=
      fun w h1 h2 h3 ↦ preB_frame h1 h2 h3 β
    obtain ⟨hV, hF, hB⟩ := ih (i + 1) (by omega) (by omega) _ hcl
    have hnt : ∀ w, (w = a i ∨ w = t i ∨ w = c i ∨ w = c (i + 1)) →
        ∀ j, j ≤ m → w ≠ t (i + 1 + j) := by
      intro w hw j hj
      rcases hw with rfl | rfl | rfl | rfl
      · exact L.at_ i (i + 1 + j) hk1 (by omega)
      · exact L.tt i (i + 1 + j) hk1 (by omega) (by omega)
      · exact (L.tc (i + 1 + j) i (by omega) hi hk1).symm
      · exact (L.tc (i + 1 + j) (i + 1) (by omega) (by omega) hk2).symm
    have v2a := hF (a i) (hnt _ (Or.inl rfl))
    have v2t := hF (t i) (hnt _ (Or.inr (Or.inl rfl)))
    have v2ci := hF (c i) (hnt _ (Or.inr (Or.inr (Or.inl rfl))))
    have v2c := hF (c (i + 1)) (hnt _ (Or.inr (Or.inr (Or.inr rfl))))
    -- restate the goal through the two halves
    have hcomp : ∀ γ, (cadd a t c (m + 1) i).perm γ =
        (postB a t c i).perm ((cadd a t c m (i + 1)).perm ((preB a t c i).perm γ)) :=
      fun _ ↦ rfl
    have hvalid : (cadd a t c (m + 1) i).Valid β ↔ (preB a t c i).Valid β ∧
        (cadd a t c m (i + 1)).Valid ((preB a t c i).perm β) ∧
        (postB a t c i).Valid ((cadd a t c m (i + 1)).perm ((preB a t c i).perm β)) :=
      Iff.rfl
    rw [hvalid, hcomp]
    generalize (preB a t c i).perm β = β1 at v1a v1t v1c v1ci hcl v1tj v1aj v1w hV hF hB v2a v2t v2ci v2c ⊢
    generalize (cadd a t c m (i + 1)).perm β1 = β2 at hF hB v2a v2t v2ci v2c ⊢
    rw [v1a] at v2a
    rw [v1t] at v2t
    rw [v1ci] at v2ci
    rw [v1c, hc1] at v2c
    have hVpost : (postB a t c i).Valid β2 := by
      simp only [postB, RProg.Valid, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne,
        toff_at_a hd, toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm,
        hai_ci.symm, hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq,
        not_false_eq_true, true_and, and_true]
      rw [v2a, v2t, v2ci, v2c]
      generalize β (a i) = x
      generalize β (t i) = y
      generalize β (c i) = z
      revert x y z
      decide
    refine ⟨⟨hVpre, hV, hVpost⟩, ?_, ?_⟩
    · -- frame
      intro w hw
      have hwt : w ≠ t i := by simpa using hw 0 (by omega)
      have hwt' : ∀ j, j ≤ m → w ≠ t (i + 1 + j) := fun j hj ↦ by
        have := hw (j + 1) (by omega)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this
      by_cases hwa : w = a i
      · subst hwa
        simp only [postB, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne, toff_at_a hd,
          toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm, hai_ci.symm,
          hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq, not_false_eq_true]
        rw [v2a, v2ci, z2_aa]
      · by_cases hwc : w = c (i + 1)
        · subst hwc
          simp only [postB, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne, toff_at_a hd,
            toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm,
            hai_ci.symm, hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq,
            not_false_eq_true]
          rw [v2a, v2t, v2ci, v2c, hc1]
          generalize β (a i) = x
          generalize β (t i) = y
          generalize β (c i) = z
          revert x y z
          decide
        · rw [postB_frame hwc hwa hwt, hF w hwt', v1w w hwa hwt hwc]
    · -- value
      have v3t : (postB a t c i).perm β2 (t i) = β (t i) + β (a i) + β (c i) := by
        simp only [postB, RProg.perm, Equiv.trans_apply, cnot_at_t, cnot_at_ne, toff_at_a hd,
          toff_at_ne, hai_ti, hai_ci, hai_c1, hti_ci, hti_c1, hci_c1, hai_ti.symm, hai_ci.symm,
          hai_c1.symm, hti_ci.symm, hti_c1.symm, hci_c1.symm, ne_eq, not_false_eq_true]
        rw [v2a, v2t, v2ci]
        generalize β (a i) = x
        generalize β (t i) = y
        generalize β (c i) = z
        revert x y z
        decide
      have v3tj : ∀ j, j < m + 1 →
          (postB a t c i).perm β2 (t (i + (j + 1))) = β2 (t (i + 1 + j)) := by
        intro j hj
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact postB_frame (L.tc (i + 1 + j) (i + 1) (by omega) (by omega) hk2)
          (L.at_ i (i + 1 + j) hk1 (by omega)).symm
          (L.tt (i + 1 + j) i (by omega) hk1 (by omega)) β2
      have eL : bval (fun j ↦ (postB a t c i).perm β2 (t (i + j))) (m + 1 + 1) =
          (β (t i) + β (a i) + β (c i)).val + 2 * bval (fun j ↦ β2 (t (i + 1 + j))) (m + 1) := by
        rw [bval_succ, bval_congr v3tj, add_zero, v3t]
      have eR1 : bval (fun j ↦ β (t (i + j))) (m + 1 + 1) =
          (β (t i)).val + 2 * bval (fun j ↦ β (t (i + 1 + j))) (m + 1) := by
        rw [bval_succ, add_zero,
          bval_congr (g := fun j ↦ β (t (i + 1 + j)))
            (fun j _ ↦ by rw [show i + (j + 1) = i + 1 + j by omega])]
      have eR2 : bval (fun j ↦ β (a (i + j))) (m + 1 + 1) =
          (β (a i)).val + 2 * bval (fun j ↦ β (a (i + 1 + j))) (m + 1) := by
        rw [bval_succ, add_zero,
          bval_congr (g := fun j ↦ β (a (i + 1 + j)))
            (fun j _ ↦ by rw [show i + (j + 1) = i + 1 + j by omega])]
      have hB' : bval (fun j ↦ β2 (t (i + 1 + j))) (m + 1) =
          (bval (fun j ↦ β (t (i + 1 + j))) (m + 1) + bval (fun j ↦ β (a (i + 1 + j))) (m + 1) +
            (β (a i) * β (t i) + β (a i) * β (c i) + β (t i) * β (c i)).val) % 2 ^ (m + 1) := by
        rw [hB, bval_congr v1tj, bval_congr v1aj, v1c, hc1]
        congr 3
        generalize β (a i) = x
        generalize β (t i) = y
        generalize β (c i) = z
        revert x y z
        decide
      have hmaj : (β (a i) * β (t i) + β (a i) * β (c i) + β (t i) * β (c i)).val =
          ((β (t i)).val + (β (a i)).val + (β (c i)).val) / 2 := by
        generalize β (a i) = x
        generalize β (t i) = y
        generalize β (c i) = z
        revert x y z
        decide
      rw [eL, eR1, eR2, hB', hmaj, z2_val3, pow_succ' 2 (m + 1),
        ripple_arith _ _ _ _ (by positivity)]
      congr 1
      omega

/-- Classical correctness of the `k`-bit adder. -/
theorem adder_spec {a t c : ℕ → Wire n} {k : ℕ} (L : Layout a t c k) (hk : 1 ≤ k)
    (β : BitAssignment n) (hβ : ∀ j, 1 ≤ j → j < k → β (c j) = 0) :
    (adder a t c k).Valid β ∧
    (∀ w, (∀ j, j < k → w ≠ t j) → (adder a t c k).perm β w = β w) ∧
    bval (fun j ↦ (adder a t c k).perm β (t j)) k =
      (bval (fun j ↦ β (t j)) k + bval (fun j ↦ β (a j)) k) % 2 ^ k := by
  rcases k with _ | _ | k
  · omega
  · -- one bit: a single CNOT
    have h1 : a 0 ≠ t 0 := L.at_ 0 0 (by omega) (by omega)
    refine ⟨trivial, ?_, ?_⟩
    · intro w hw
      exact cnot_at_ne (hw 0 (by omega)) β
    · show bval (fun j ↦ cnotPerm (a 0) (t 0) β (t j)) 1 = _
      simp only [bval, zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one, cnot_at_t h1]
      generalize β (t 0) = x
      generalize β (a 0) = y
      revert x y
      decide
  · have h01 : a 0 ≠ t 0 := L.at_ 0 0 (by omega) (by omega)
    have h02 : a 0 ≠ c 1 := L.ac 0 1 (by omega) le_rfl (by omega)
    have h03 : t 0 ≠ c 1 := L.tc 0 1 (by omega) le_rfl (by omega)
    have hc1 : β (c 1) = 0 := hβ 1 le_rfl (by omega)
    have hd : a 0 ≠ t 0 ∧ a 0 ≠ c 1 ∧ t 0 ≠ c 1 := ⟨h01, h02, h03⟩
    have v1c : toffPerm (a 0) (t 0) (c 1) β (c 1) = β (a 0) * β (t 0) := by
      rw [toff_at_a hd, hc1, zero_add]
    have hcl : ∀ j, 1 ≤ j → j ≤ k → toffPerm (a 0) (t 0) (c 1) β (c (1 + j)) = 0 := by
      intro j hj1 hjk
      rw [toff_at_ne (L.cc (1 + j) 1 (by omega) (by omega) le_rfl (by omega) (by omega))]
      exact hβ (1 + j) (by omega) (by omega)
    have v1tj : ∀ j, j < k + 1 → toffPerm (a 0) (t 0) (c 1) β (t (1 + j)) = β (t (1 + j)) :=
      fun j hj ↦ toff_at_ne (L.tc (1 + j) 1 (by omega) le_rfl (by omega)) β
    have v1aj : ∀ j, j < k + 1 → toffPerm (a 0) (t 0) (c 1) β (a (1 + j)) = β (a (1 + j)) :=
      fun j hj ↦ toff_at_ne (L.ac (1 + j) 1 (by omega) le_rfl (by omega)) β
    have v1w : ∀ w, w ≠ c 1 → toffPerm (a 0) (t 0) (c 1) β w = β w :=
      fun w hw ↦ toff_at_ne hw β
    obtain ⟨hV, hF, hB⟩ := cadd_spec L k 1 le_rfl (by omega) _ hcl
    have hnt : ∀ w, (w = a 0 ∨ w = t 0 ∨ w = c 1) → ∀ j, j ≤ k → w ≠ t (1 + j) := by
      intro w hw j hj
      rcases hw with rfl | rfl | rfl
      · exact L.at_ 0 (1 + j) (by omega) (by omega)
      · exact L.tt 0 (1 + j) (by omega) (by omega) (by omega)
      · exact (L.tc (1 + j) 1 (by omega) le_rfl (by omega)).symm
    have v2a := hF (a 0) (hnt _ (Or.inl rfl))
    have v2t := hF (t 0) (hnt _ (Or.inr (Or.inl rfl)))
    have v2c := hF (c 1) (hnt _ (Or.inr (Or.inr rfl)))
    have hcomp : ∀ γ, (adder a t c (k + 1 + 1)).perm γ = cnotPerm (a 0) (t 0)
        (toffPerm (a 0) (t 0) (c 1) ((cadd a t c k 1).perm (toffPerm (a 0) (t 0) (c 1) γ))) :=
      fun _ ↦ rfl
    have hvalid : (adder a t c (k + 1 + 1)).Valid β ↔ β (c 1) = 0 ∧
        (cadd a t c k 1).Valid (toffPerm (a 0) (t 0) (c 1) β) ∧
        (((cadd a t c k 1).perm (toffPerm (a 0) (t 0) (c 1) β)) (c 1) =
          ((cadd a t c k 1).perm (toffPerm (a 0) (t 0) (c 1) β)) (a 0) *
          ((cadd a t c k 1).perm (toffPerm (a 0) (t 0) (c 1) β)) (t 0) ∧ True) :=
      Iff.rfl
    rw [hvalid, hcomp]
    generalize toffPerm (a 0) (t 0) (c 1) β = β1 at v1c hcl v1tj v1aj v1w hV hF hB v2a v2t v2c ⊢
    generalize (cadd a t c k 1).perm β1 = β2 at hF hB v2a v2t v2c ⊢
    rw [v1w _ h02] at v2a
    rw [v1w _ h03] at v2t
    rw [v1c] at v2c
    refine ⟨⟨hc1, hV, ?_, trivial⟩, ?_, ?_⟩
    · rw [v2a, v2t, v2c]
    · intro w hw
      have hwt : w ≠ t 0 := hw 0 (by omega)
      rw [cnot_at_ne hwt]
      by_cases hwc : w = c 1
      · subst hwc
        rw [toff_at_a hd, v2a, v2t, v2c, hc1, CharTwo.add_self_eq_zero]
      · rw [toff_at_ne hwc, hF w (fun j hj ↦ hw (1 + j) (by omega)), v1w w hwc]
    · have v3t : cnotPerm (a 0) (t 0) (toffPerm (a 0) (t 0) (c 1) β2) (t 0) =
          β (t 0) + β (a 0) := by
        rw [cnot_at_t h01, toff_at_ne h03, toff_at_ne h02, v2a, v2t]
      have v3tj : ∀ j, j < k + 1 →
          cnotPerm (a 0) (t 0) (toffPerm (a 0) (t 0) (c 1) β2) (t (j + 1)) = β2 (t (1 + j)) := by
        intro j hj
        rw [show j + 1 = 1 + j by omega,
          cnot_at_ne (L.tt (1 + j) 0 (by omega) (by omega) (by omega)),
          toff_at_ne (L.tc (1 + j) 1 (by omega) le_rfl (by omega))]
      have eL : bval (fun j ↦ cnotPerm (a 0) (t 0) (toffPerm (a 0) (t 0) (c 1) β2) (t j))
          (k + 1 + 1) = (β (t 0) + β (a 0)).val + 2 * bval (fun j ↦ β2 (t (1 + j))) (k + 1) := by
        rw [bval_succ, bval_congr v3tj, v3t]
      have eR1 : bval (fun j ↦ β (t j)) (k + 1 + 1) =
          (β (t 0)).val + 2 * bval (fun j ↦ β (t (1 + j))) (k + 1) := by
        rw [bval_succ, bval_congr (g := fun j ↦ β (t (1 + j)))
          (fun j _ ↦ by rw [show j + 1 = 1 + j by omega])]
      have eR2 : bval (fun j ↦ β (a j)) (k + 1 + 1) =
          (β (a 0)).val + 2 * bval (fun j ↦ β (a (1 + j))) (k + 1) := by
        rw [bval_succ, bval_congr (g := fun j ↦ β (a (1 + j)))
          (fun j _ ↦ by rw [show j + 1 = 1 + j by omega])]
      have hs : (β (t 0) + β (a 0)).val = ((β (t 0)).val + (β (a 0)).val + 0) % 2 := by
        generalize β (t 0) = x
        generalize β (a 0) = y
        revert x y
        decide
      have hmaj : (β (a 0) * β (t 0)).val = ((β (t 0)).val + (β (a 0)).val + 0) / 2 := by
        generalize β (t 0) = x
        generalize β (a 0) = y
        revert x y
        decide
      rw [eL, eR1, eR2, hB, bval_congr v1tj, bval_congr v1aj, v1c, hs, hmaj,
        pow_succ' 2 (k + 1), ripple_arith _ _ _ _ (by positivity)]
      congr 1
      omega

/-! ## Gate counts -/

theorem cadd_nT {a t c : ℕ → Wire n} {k : ℕ} (L : Layout a t c k) (m : ℕ) :
    ∀ i, 1 ≤ i → i + m < k → (cadd a t c m i).nT = 4 * m := by
  induction m with
  | zero => intro i _ _; rfl
  | succ m ih =>
    intro i hi hik
    have hd : a i ≠ t i ∧ a i ≠ c (i + 1) ∧ t i ≠ c (i + 1) :=
      ⟨L.at_ i i (by omega) (by omega), L.ac i (i + 1) (by omega) (by omega) (by omega),
        L.tc i (i + 1) (by omega) (by omega) (by omega)⟩
    have h := ih (i + 1) (by omega) (by omega)
    simp only [cadd, preB, postB, RProg.nT, if_pos hd, h]
    ring

theorem adder_nT {a t c : ℕ → Wire n} {k : ℕ} (L : Layout a t c k) :
    (adder a t c k).nT = 4 * (k - 1) := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · have hd : a 0 ≠ t 0 ∧ a 0 ≠ c 1 ∧ t 0 ≠ c 1 :=
      ⟨L.at_ 0 0 (by omega) (by omega), L.ac 0 1 (by omega) le_rfl (by omega),
        L.tc 0 1 (by omega) le_rfl (by omega)⟩
    have h := cadd_nT L k 1 le_rfl (by omega)
    simp only [adder, RProg.nT, if_pos hd, h]
    omega

theorem cadd_nT_le (a t c : ℕ → Wire n) (m : ℕ) : ∀ i, (cadd a t c m i).nT ≤ 4 * m := by
  induction m with
  | zero => intro i; simp [cadd, RProg.nT]
  | succ m ih =>
    intro i
    have h := ih (i + 1)
    simp only [cadd, preB, postB, RProg.nT]
    split_ifs <;> omega

theorem adder_nT_le (a t c : ℕ → Wire n) (k : ℕ) : (adder a t c k).nT ≤ 4 * (k - 1) := by
  rcases k with _ | _ | k
  · simp [adder, RProg.nT]
  · simp [adder, RProg.nT]
  · have h := cadd_nT_le a t c k 1
    simp only [adder, RProg.nT]
    split_ifs <;> omega

/-! ## Placement on the arcsin-spec registers -/

/-- `b` wires: data positions `0, …, k-1`. -/
def tW {k : ℕ} (rData : QRegister (2 * k) n) (hk : 0 < k) (i : ℕ) : Wire n :=
  rData ⟨i % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- `y` wires: data positions `k, …, 2k-1`. -/
def aW {k : ℕ} (rData : QRegister (2 * k) n) (hk : 0 < k) (i : ℕ) : Wire n :=
  rData ⟨(k + i) % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- Carry wires `c 1, …, c (k-1)`: ancilla positions `0, …, k-2`. -/
def cW {k : ℕ} (rData : QRegister (2 * k) n) (rAnc : QRegister (k - 1) n) (hk : 0 < k)
    (i : ℕ) : Wire n :=
  if h : 0 < k - 1 then rAnc ⟨(i - 1) % (k - 1), Nat.mod_lt _ h⟩ else tW rData hk 0

/-- The adder program on the arcsin-spec registers (no disjointness hypothesis needed: degenerate
gates compile to the identity). -/
def adderProgram {Var : Type} (v : Var) (k : ℕ) (rData : QRegister (2 * k) n)
    (rAnc : QRegister (k - 1) n) : DynamicCircuit Var n :=
  if hk : 0 < k then (adder (aW rData hk) (tW rData hk) (cW rData rAnc hk) k).toDyn v
  else .identity

theorem layout_of_disjoint {k : ℕ} (rData : QRegister (2 * k) n) (rAnc : QRegister (k - 1) n)
    (hdisj : rData.DisjointWires rAnc) (hk : 0 < k) :
    Layout (aW rData hk) (tW rData hk) (cW rData rAnc hk) k := by
  have hD : ∀ x y, rData x = rData y → x = y := fun x y h ↦ rData.wires.injective h
  have hA : ∀ x y, rAnc x = rAnc y → x = y := fun x y h ↦ rAnc.wires.injective h
  have hX : ∀ x y, rData x ≠ rAnc y := QRegister.disjoint_iff.mp hdisj
  have hcW : ∀ j, 1 ≤ j → j < k → ∃ h : 0 < k - 1,
      cW rData rAnc hk j = rAnc ⟨(j - 1) % (k - 1), Nat.mod_lt _ h⟩ := by
    intro j hj1 hjk
    have h : 0 < k - 1 := by omega
    exact ⟨h, by simp only [cW, dif_pos h]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    have := congrArg Fin.val (hD _ _ heq)
    simp only [Nat.mod_eq_of_lt (show k + i < 2 * k by omega),
      Nat.mod_eq_of_lt (show j < 2 * k by omega)] at this
    omega
  · intro i j hi hj1 hj heq
    obtain ⟨_, he⟩ := hcW j hj1 hj
    exact hX _ _ (heq.trans he)
  · intro i j hi hj1 hj heq
    obtain ⟨_, he⟩ := hcW j hj1 hj
    exact hX _ _ (heq.trans he)
  · intro i j hi hj hij heq
    have := congrArg Fin.val (hD _ _ heq)
    simp only [Nat.mod_eq_of_lt (show k + i < 2 * k by omega),
      Nat.mod_eq_of_lt (show k + j < 2 * k by omega)] at this
    omega
  · intro i j hi hj hij heq
    have := congrArg Fin.val (hD _ _ heq)
    simp only [Nat.mod_eq_of_lt (show i < 2 * k by omega),
      Nat.mod_eq_of_lt (show j < 2 * k by omega)] at this
    omega
  · intro i j hi1 hi hj1 hj hij heq
    obtain ⟨_, hei⟩ := hcW i hi1 hi
    obtain ⟨_, hej⟩ := hcW j hj1 hj
    have := congrArg Fin.val (hA _ _ (hei.symm.trans (heq.trans hej)))
    simp only [Nat.mod_eq_of_lt (show i - 1 < k - 1 by omega),
      Nat.mod_eq_of_lt (show j - 1 < k - 1 by omega)] at this
    omega

/-! ## Basis-index arithmetic -/

theorem basisBits_symm_val (q : ℕ) (f : BitAssignment q) :
    ((basisBits q).symm f).val = ∑ i : Fin q, (f i).val * 2 ^ (i : ℕ) := by
  simp only [basisBits, Equiv.symm_trans_apply, Equiv.symm_symm, finFunctionFinEquiv_apply]
  rfl

theorem equalTableAddPerm_id_val (k : ℕ) (E : Fin (2 ^ (2 * k))) :
    ((equalTableAddPerm (k := k) id) E).val =
      (E.val % 2 ^ k + E.val / 2 ^ k) % 2 ^ k + 2 ^ k * (E.val / 2 ^ k) := by
  simp [equalTableAddPerm, splitEqualBasisEquiv, splitBasisEquiv, addRightShear,
    finProdFinEquiv_apply_val, Fin.val_add, Fin.coe_divNat, Fin.coe_modNat]

/-- Value of a data-register bit assignment, split into its `b` and `y` halves. -/
theorem data_val {k : ℕ} (rData : QRegister (2 * k) n) (hk : 0 < k) (γ : BitAssignment n) :
    ((basisBits (2 * k)).symm (fun i ↦ γ (rData i))).val =
      bval (fun j ↦ γ (tW rData hk j)) k + 2 ^ k * bval (fun j ↦ γ (aW rData hk j)) k := by
  have h1 : ∑ i : Fin (2 * k), (γ (rData i)).val * 2 ^ (i : ℕ) =
      ∑ i : Fin (2 * k), (fun j : ℕ ↦ (γ (tW rData hk j)).val * 2 ^ j) (i : ℕ) := by
    apply Finset.sum_congr rfl
    intro i _
    have : tW rData hk (i : ℕ) = rData i := by
      simp only [tW]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    beta_reduce
    rw [this]
  calc ((basisBits (2 * k)).symm (fun i ↦ γ (rData i))).val
      = ∑ i : Fin (2 * k), (γ (rData i)).val * 2 ^ (i : ℕ) := basisBits_symm_val _ _
    _ = ∑ i : Fin (2 * k), (fun j : ℕ ↦ (γ (tW rData hk j)).val * 2 ^ j) (i : ℕ) := h1
    _ = ∑ j ∈ Finset.range (2 * k), (γ (tW rData hk j)).val * 2 ^ j :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (γ (tW rData hk j)).val * 2 ^ j) (2 * k)
    _ = bval (fun j ↦ γ (tW rData hk j)) (k + k) := by rw [← two_mul]; rfl
    _ = bval (fun j ↦ γ (tW rData hk j)) k +
          2 ^ k * bval (fun j ↦ γ (tW rData hk (k + j))) k := bval_add _ k k
    _ = bval (fun j ↦ γ (tW rData hk j)) k + 2 ^ k * bval (fun j ↦ γ (aW rData hk j)) k := rfl

/-- The data-register index of the adder output is the table-addition permutation of the input
index, given the classical adder specification. -/
theorem adder_index {k : ℕ} (rData : QRegister (2 * k) n) (hk : 0 < k) (out β : BitAssignment n)
    (hB : bval (fun j ↦ out (tW rData hk j)) k =
      (bval (fun j ↦ β (tW rData hk j)) k + bval (fun j ↦ β (aW rData hk j)) k) % 2 ^ k)
    (hay : ∀ j, j < k → out (aW rData hk j) = β (aW rData hk j)) :
    (basisBits (2 * k)).symm (fun i ↦ out (rData i)) =
      (equalTableAddPerm (k := k) id) ((basisBits (2 * k)).symm (fun i ↦ β (rData i))) := by
  apply Fin.ext
  rw [equalTableAddPerm_id_val, data_val rData hk, data_val rData hk, hB, bval_congr hay]
  have hBlt := bval_lt (fun j ↦ β (tW rData hk j)) k
  have hpow : 0 < 2 ^ k := by positivity
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBlt, Nat.add_mul_div_left _ _ hpow,
    Nat.div_eq_of_lt hBlt, zero_add]

/-! ## Main theorem -/

section Main

variable {Var : Type} [DecidableEq Var]

/-- **Correctness of the adder.** For every width `k ≥ 1` and every disjoint placement of the data register
(`k` wires of `b` followed by `k` wires of `y`) and the `k - 1` carry ancillas, the Gidney adder
realizes `|y⟩|b⟩ ↦ |y⟩|(b + y) mod 2^k⟩` (= `arcsinTableUnitary id`) as a clean subroutine. -/
theorem adder_realizes (v : Var) {k : ℕ} (hk : 1 ≤ k) (rData : QRegister (2 * k) n)
    (rAnc : QRegister (k - 1) n) (hdisj : rData.DisjointWires rAnc) :
    RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary (k := k) id)
      (adderProgram v k rData rAnc).compile := by
  have hk0 : 0 < k := hk
  have L := layout_of_disjoint rData rAnc hdisj hk0
  set a := aW rData hk0
  set t := tW rData hk0
  set c := cW rData rAnc hk0
  have hprog : adderProgram v k rData rAnc = (adder a t c k).toDyn v := by
    simp only [adderProgram, dif_pos hk0]
    rfl
  rw [hprog]
  -- the target permutation on bit assignments
  let σ : Equiv.Perm (Fin (2 ^ (2 * k))) := equalTableAddPerm (k := k) id
  let h : Equiv.Perm (BitAssignment n) := (basisBits n).permCongr (liftPerm rData σ)
  have hU : rData.embedUnitary (arcsinTableUnitary (k := k) id) = gU h := by
    rw [arcsinTableUnitary, embedUnitary_permutationUnitary, gU]
    congr 1
    ext x
    simp [h, Equiv.permCongr_apply]
    rfl
  have hclean : ∀ β, Clean rAnc β → ∀ j, 1 ≤ j → j < k → β (c j) = 0 := by
    intro β hβ j hj1 hjk
    have hpos : 0 < k - 1 := by omega
    simp only [c, cW, dif_pos hpos]
    exact hβ _
  have hS : SoundF v ((adder a t c k).toDyn v) (Clean rAnc) (adder a t c k).perm :=
    sound_weaken (RProg.sound v _) fun β hβ ↦ (adder_spec L hk β (hclean β hβ)).1
  -- bits of `h β`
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
  have hgh : ∀ β, Clean rAnc β → (adder a t c k).perm β = h β := by
    intro β hβ
    obtain ⟨hV, hF, hB⟩ := adder_spec L hk β (hclean β hβ)
    have ht_range : ∀ w, w ∉ Set.range rData.wires → ∀ j, j < k → w ≠ t j := by
      intro w hw j _ heq
      exact hw ⟨_, heq.symm⟩
    have hay : ∀ j, j < k → (adder a t c k).perm β (a j) = β (a j) := by
      intro j hj
      exact hF _ fun j' hj' ↦ L.at_ j j' hj hj'
    have hdata : (basisBits (2 * k)).symm (fun i ↦ (adder a t c k).perm β (rData i)) =
        σ (rData.extractIndex ((basisBits n).symm β)) := by
      rw [hext]
      exact adder_index rData hk0 _ β hB hay
    funext w
    by_cases hw : w ∈ Set.range rData.wires
    · obtain ⟨i, rfl⟩ := hw
      rw [hh_in, ← hdata, Equiv.apply_symm_apply]
    · rw [hh_out β w hw, hF w (ht_range w hw)]
  have hh : ∀ β, Clean rAnc β → Clean rAnc (h β) := by
    intro β hβ j
    rw [hh_out β _ (fun hm ↦ ?_)]
    · exact hβ j
    · obtain ⟨i, hi⟩ := hm
      exact QRegister.disjoint_iff.mp hdisj i j hi
  exact realizes_of_sound v rData rAnc hdisj _ _ _ h hU hS hgh hh

/-- **Gate count of the adder.** On disjoint placements the adder uses exactly `4 (k - 1)` `T` gates and
no `TOFF`; on every placement it uses at most `4 (k - 1)` `T` gates and no `TOFF`. -/
theorem adder_counts (v : Var) {k : ℕ} (hk : 1 ≤ k) (rData : QRegister (2 * k) n)
    (rAnc : QRegister (k - 1) n) (hdisj : rData.DisjointWires rAnc) :
    (adderProgram v k rData rAnc).count PrimitiveGate.T = 4 * (k - 1) ∧
      (adderProgram v k rData rAnc).count PrimitiveGate.TOFF = 0 := by
  have hk0 : 0 < k := hk
  simp only [adderProgram, dif_pos hk0]
  exact ⟨(RProg.count_T v _).trans (adder_nT (layout_of_disjoint rData rAnc hdisj hk0)),
    RProg.count_TOFF v _⟩

theorem adder_counts_le (v : Var) (k : ℕ) (rData : QRegister (2 * k) n)
    (rAnc : QRegister (k - 1) n) :
    (adderProgram v k rData rAnc).count PrimitiveGate.T ≤ 4 * (k - 1) ∧
      (adderProgram v k rData rAnc).count PrimitiveGate.TOFF = 0 := by
  by_cases hk0 : 0 < k
  · simp only [adderProgram, dif_pos hk0]
    exact ⟨(RProg.count_T v _).trans_le (adder_nT_le _ _ _ k), RProg.count_TOFF v _⟩
  · simp only [adderProgram, dif_neg hk0]
    simp

end Main

/-- The same theorem with the arcsin spec's own classical variable. -/
theorem adder_realizes_arcsinVar {k : ℕ} (hk : 1 ≤ k) (rData : QRegister (2 * k) n)
    (rAnc : QRegister (k - 1) n) (hdisj : rData.DisjointWires rAnc) :
    RealizesCleanSubroutine rData rAnc hdisj (arcsinTableUnitary (k := k) id)
      (adderProgram Arcsin.Var.v k rData rAnc).compile :=
  adder_realizes Arcsin.Var.v hk rData rAnc hdisj

end A5Q.Lk

