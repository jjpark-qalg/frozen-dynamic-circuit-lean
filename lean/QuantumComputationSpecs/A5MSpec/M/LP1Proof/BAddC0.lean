/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Statement of the circuit block `b_add_C0` with the phase-debt judgment of `Debt.lean`, and the L-P1
pilot end point. Circuit: `circuit.kmb`, SHA-256
2492e308829fde65fcadddbd2b2ae4130aaebf2aa4a720c24fd2f2cc0a3857d4 (108 qubits). Block: instruction
body [10722, 11211) (489 instructions, `BAddC0Data.lean`). Wires are the kmb qubit numbers (n =
108), store variables the kmb bit numbers.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Debt
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.Helpers
public import QuantumComputationSpecs.A5MSpec.M.LP1Spec.BAddC0Data
public import QuantumComputationSpecs.A5MSpec.M.LP1Proof.B1Proof

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1Spec

/-! ## Register values on bit assignments (generic) -/

section Regs
variable {n : ℕ}

/-- Little-endian value of the bits on the wires `ws` (`ws 0` is bit 0). -/
def regVal {k : ℕ} (ws : Fin k → Wire n) (β : BitAssignment n) : ℕ :=
  ∑ i : Fin k, (β (ws i)).val * 2 ^ (i : ℕ)

/-- Write the low `k` bits of `v` onto the wires `ws` (first matching position if `ws` repeats). -/
def regWrite {k : ℕ} (ws : Fin k → Wire n) (v : ℕ) (β : BitAssignment n) : BitAssignment n :=
  fun w ↦ match (List.finRange k).find? (fun i ↦ decide (ws i = w)) with
    | some i => if v.testBit i then 1 else 0
    | none => β w

/-- The record bit of store variable `v` as read by kmb `… if bv` and by `qIf (fun σ ↦ σ v = 1)`:
`1` iff the stored value is `1`. -/
def recBit {Var : Type} (σ : Store Var) (v : Var) : ZMod 2 := if σ v = 1 then 1 else 0

end Regs

namespace BAddC0

/-- Number of wires (= qubits of the circuit). -/
abbrev N : ℕ := 108

/-- The program of the block: the fixed translation (`Kmb.lean`) of its kmx instructions. -/
def program : DynamicCircuit ℕ N := translate block

/-- `y` register, bit `i` on qubit `i` (q0–q24).  At this point `y[0..22] = U`, `y[23] = flag`,
`y[24] = s`. -/
def yW (i : Fin 25) : Wire N := ⟨i.val, by unfold N; omega⟩

/-- `b` register, bit `i` on qubit `25 + i` (q25–q49). -/
def bW (i : Fin 25) : Wire N := ⟨25 + i.val, by unfold N; omega⟩

/-- The sign qubit `s = y[24]` (q24). -/
def sW : Wire N := 24

/-- The C0 word: bit `i` of `c0` is on qubit `c0W i`. -/
def c0W : Fin 23 → Wire N :=
  ![79, 98, 97, 67, 83, 96, 95, 94, 60, 62, 61, 66, 65, 99, 75, 59, 58, 56, 102, 103, 54, 104, 105]

/-- Block-internal ancillas (carries and comparator bits), `|0⟩` at entry and exit. -/
def scratchW : Fin 6 → Wire N := ![51, 52, 53, 101, 106, 107]

/-- Store variable of record bit `i` (kmb bit `81+i`). -/
def recVar (i : Fin 23) : ℕ := 81 + i

/-- Store variables written by the block: `b0` (immediately corrected measurements) and the records `b81..b103`. -/
def wr (v : ℕ) : Prop := v = 0 ∨ (81 ≤ v ∧ v < 104)

/-- `2^25 - 1`. -/
def M25 : ℕ := 2 ^ 25 - 1

/-- The new `b`: `((b xor s·M25) + c0) mod 2^25`. -/
def bNew (β : BitAssignment N) : ℕ :=
  ((regVal bW β ^^^ (β sW).val * M25) + regVal c0W β) % 2 ^ 25

/-- **Data function of the block** (all inputs): `b ← ((b ⊕ s·M25) + c0) mod 2^25`, `c0 ← 0`,
every other wire unchanged. -/
def g (β : BitAssignment N) : BitAssignment N :=
  regWrite c0W 0 (regWrite bW (bNew β) β)

/-- **Valid inputs** for a word function `F` (value of `y` ↦ value of the C0 word):
`c0 = F(y) mod 2^23` and the six block ancillas are `0`.  Other wires are arbitrary.
In the circuit, `F` is the C0 part of the table word `W(U, flag)` written by `walk_load`. -/
def valid (F : ℕ → ℕ) (β : BitAssignment N) : Prop :=
  regVal c0W β = F (regVal yW β) % 2 ^ 23 ∧ ∀ j, β (scratchW j) = 0

/-- **The debt of the block**: `(-1)^(m · F(y))`, `m` = the record bits `b81..b103` in the store,
`y` read on the output state (the block does not change `y`). -/
def debt (F : ℕ → ℕ) : Debt ℕ N := fun σ γ ↦
  ∑ i : Fin 23, recBit σ (recVar i) * (if (F (regVal yW γ)).testBit i then 1 else 0)

/-! ### Main theorems for the block -/

/-- **B1 (block realization with debt).** For every word function `F`, the translated block
realizes the data function `g` on the valid inputs, writes only `wr`, needs no incoming debt and
leaves the debt `debt F`, to be paid later (in the circuit by `joint_walk`). -/
theorem block_realizes (F : ℕ → ℕ) :
    RealizesWithDebt program (valid F) g wr noDebt (debt F) := by
  exact LP1Proof.B1.block_realizes' F

/-- **B2 (cost).** T count of the translated block = 4 × 45 clean ANDs. -/
theorem block_count_T : program.count PrimitiveGate.T = 4 * 45 := by
  decide +kernel

/-- **B3 (cost).** No primitive Toffoli. -/
theorem block_count_TOFF : program.count PrimitiveGate.TOFF = 0 := by
  decide +kernel

/-- **B4 (injectivity, needed to compose).** `g` is injective on the valid inputs. -/
theorem g_injOn (F : ℕ → ℕ) :
    ∀ β β', valid F β → valid F β' → g β = g β' → β = β' := by
  intro β β' hv hv' hgg
  have hinjk : ∀ (k : ℕ) (b b' : Fin k → ZMod 2),
      (∑ i : Fin k, (b i).val * 2 ^ (i : ℕ)) = ∑ i : Fin k, (b' i).val * 2 ^ (i : ℕ) → b = b' := by
    intro k
    induction k with
    | zero => intro b b' _; funext i; exact i.elim0
    | succ k ih =>
      intro b b' h
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      have e1 : ∀ c : Fin (k + 1) → ZMod 2,
          ∑ i : Fin k, (c i.succ).val * 2 ^ ((i.succ : Fin (k + 1)) : ℕ) =
            2 * ∑ i : Fin k, (c i.succ).val * 2 ^ (i : ℕ) := by
        intro c; rw [Finset.mul_sum]; congr 1; funext i; simp only [Fin.val_succ, pow_succ]; ring
      rw [e1, e1] at h
      have h0 : (b 0).val < 2 := ZMod.val_lt _
      have h0' : (b' 0).val < 2 := ZMod.val_lt _
      simp only [Fin.val_zero, _root_.pow_zero, mul_one] at h
      have hb0 : (b 0).val = (b' 0).val := by omega
      have hrest := ih (fun i ↦ b i.succ) (fun i ↦ b' i.succ) (by omega)
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ZMod.val_injective _ hb0
      · exact congrFun hrest j
  have hlt : ∀ (k : ℕ) (b : Fin k → ZMod 2), (∑ i : Fin k, (b i).val * 2 ^ (i : ℕ)) < 2 ^ k := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [Fin.sum_univ_succ]
      have e1 : ∑ i : Fin k, (b i.succ).val * 2 ^ ((i.succ : Fin (k + 1)) : ℕ) =
            2 * ∑ i : Fin k, (b i.succ).val * 2 ^ (i : ℕ) := by
        rw [Finset.mul_sum]; congr 1; funext i; simp only [Fin.val_succ, pow_succ]; ring
      rw [e1]
      have h0 : (b 0).val < 2 := ZMod.val_lt _
      have := ih (fun i ↦ b i.succ)
      simp only [Fin.val_zero, _root_.pow_zero, mul_one, pow_succ]
      omega
  have hc0_b : ∀ i : Fin 25, (List.finRange 23).find? (fun j ↦ decide (c0W j = bW i)) = none := by
    decide +kernel
  have hb_b : ∀ i : Fin 25, (List.finRange 25).find? (fun j ↦ decide (bW j = bW i)) = some i := by
    decide +kernel
  have hc0_y : ∀ i : Fin 25, (List.finRange 23).find? (fun j ↦ decide (c0W j = yW i)) = none := by
    decide +kernel
  have hb_y : ∀ i : Fin 25, (List.finRange 25).find? (fun j ↦ decide (bW j = yW i)) = none := by
    decide +kernel
  have hsW : sW = yW 24 := by decide +kernel
  have hy : ∀ i, β (yW i) = β' (yW i) := by
    intro i
    have hw := congrFun hgg (yW i)
    simpa only [g, regWrite, hc0_y i, hb_y i] using hw
  have hry : regVal yW β = regVal yW β' := by
    unfold regVal; exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i]
  have hc0eq : ∀ i, β (c0W i) = β' (c0W i) := by
    have hc0v : regVal c0W β = regVal c0W β' := by rw [hv.1, hv'.1, hry]
    exact fun i ↦ congrFun (hinjk 23 (fun i ↦ β (c0W i)) (fun i ↦ β' (c0W i)) hc0v) i
  have hs : β sW = β' sW := by rw [hsW]; exact hy 24
  have hbit : ∀ i : Fin 25, (bNew β).testBit i = (bNew β').testBit i := by
    intro i
    have hw := congrFun hgg (bW i)
    simp only [g, regWrite, hc0_b i, hb_b i] at hw
    revert hw
    cases (bNew β).testBit i <;> cases (bNew β').testBit i <;> simp
  have hbn : bNew β = bNew β' := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 25
    · exact hbit ⟨j, hj⟩
    · have h1 : bNew β < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : bNew β' < 2 ^ j :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hbv : regVal bW β = regVal bW β' := by
    have hB : regVal bW β < 2 ^ 25 := hlt 25 (fun i ↦ β (bW i))
    have hB' : regVal bW β' < 2 ^ 25 := hlt 25 (fun i ↦ β' (bW i))
    have ht : (β sW).val * M25 < 2 ^ 25 := by
      have : (β sW).val < 2 := ZMod.val_lt _
      unfold M25; interval_cases (β sW).val <;> norm_num
    have hx : regVal bW β ^^^ (β sW).val * M25 < 2 ^ 25 := Nat.xor_lt_two_pow hB ht
    have hx' : regVal bW β' ^^^ (β sW).val * M25 < 2 ^ 25 := Nat.xor_lt_two_pow hB' ht
    unfold bNew at hbn
    have hc0v : regVal c0W β = regVal c0W β' := by rw [hv.1, hv'.1, hry]
    rw [← hs, ← hc0v] at hbn
    have hxx : regVal bW β ^^^ (β sW).val * M25 = regVal bW β' ^^^ (β sW).val * M25 := by
      rw [show (2 : ℕ) ^ 25 = 33554432 by norm_num] at hx hx' hbn
      omega
    calc regVal bW β = (regVal bW β ^^^ (β sW).val * M25) ^^^ (β sW).val * M25 := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = (regVal bW β' ^^^ (β sW).val * M25) ^^^ (β sW).val * M25 := by rw [hxx]
      _ = regVal bW β' := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hbeq : ∀ i, β (bW i) = β' (bW i) :=
    fun i ↦ congrFun (hinjk 25 (fun i ↦ β (bW i)) (fun i ↦ β' (bW i)) hbv) i
  funext w
  have hw := congrFun hgg w
  simp only [g, regWrite] at hw
  rcases hc : (List.finRange 23).find? (fun j ↦ decide (c0W j = w)) with _ | i
  · rcases hb : (List.finRange 25).find? (fun j ↦ decide (bW j = w)) with _ | i
    · simpa only [hc, hb] using hw
    · have e : bW i = w := by simpa using List.find?_some hb
      rw [← e]; exact hbeq i
  · have e : c0W i = w := by simpa using List.find?_some hc
    rw [← e]; exact hc0eq i

/-! ## Pilot end point: closing the debt -/

/-- **B5 (closure with any loader and corrector).** If `L` cleanly produces valid inputs and
`C` pays exactly `debt F` (incoming debt `debt F`, no outgoing debt), then
`L ; block ; C` is a clean realization of the composed data function. -/
theorem closes_with (F : ℕ → ℕ) (L C : DynamicCircuit ℕ N)
    {SL SC : BitAssignment N → Prop} {gL gC : BitAssignment N → BitAssignment N}
    {wrL wrC : ℕ → Prop}
    (hL : RealizesCleanOn L SL gL wrL) (hC : RealizesWithDebt C SC gC wrC (debt F) noDebt)
    (hLB : ∀ β, SL β → valid F (gL β)) (hBC : ∀ β, valid F β → SC (g β))
    (hCinj : ∀ β β', SC β → SC β' → gC β = gC β' → β = β') :
    RealizesCleanOn (.seq L (.seq program C)) SL (gC ∘ g ∘ gL)
      (fun v ↦ wrL v ∨ wr v ∨ wrC v) := by
  have hPC := realizesWithDebt_seq (block_realizes F) hC hBC hCinj
  have hinj : ∀ β β', valid F β → valid F β' → (gC ∘ g) β = (gC ∘ g) β' → β = β' :=
    fun β β' hβ hβ' he ↦ g_injOn F β β' hβ hβ' (hCinj _ _ (hBC _ hβ) (hBC _ hβ') he)
  have h := realizesWithDebt_seq hL hPC hLB hinj
  rw [← Function.comp_assoc]
  exact h

/-! ### A concrete instance: linear loader `c0 ← y mod 2^23`, store-reading corrector -/

/-- Fold a list of dynamic circuits into a sequence. -/
def dseq : List (DynamicCircuit ℕ N) → DynamicCircuit ℕ N
  | [] => .identity
  | c :: cs => .seq c (dseq cs)

/-- Loader: `c0[i] ^= y[i]` for `i < 23` (Clifford). -/
def loaderLin : DynamicCircuit ℕ N :=
  dseq (List.ofFn fun i : Fin 23 ↦
    if h : yW ⟨i.val, by omega⟩ ≠ c0W i then
      .circuit (Circuit.CNOT (yW ⟨i.val, by omega⟩) (c0W i) h)
    else .identity)

/-- Corrector: for each record bit `i`, `Z y[i]` if the store variable `b(81+i)` is `1`
(pays `(-1)^(m · (y mod 2^23))`; Clifford, reads the store only). -/
def correctorLin : DynamicCircuit ℕ N :=
  dseq (List.ofFn fun i : Fin 23 ↦
    .qIf (fun σ ↦ σ (recVar i) = 1) (.circuit (Circuit.Z (yW ⟨i.val, by omega⟩))) .identity)

/-- The closed pilot program: loader ; actual block ; corrector. -/
def programLin : DynamicCircuit ℕ N := .seq loaderLin (.seq program correctorLin)

/-- Data wires: positions 0..24 = `b` (q25–q49), 25..49 = `y` (q0–q24) (b first, like the
official arcsin specification). -/
def rData : QRegister 50 N where
  wires := ⟨fun i ↦ if h : i.val < 25 then ⟨25 + i.val, by unfold N; omega⟩
      else ⟨i.val - 25, by unfold N; omega⟩, by
    intro a b hab
    have h := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.val < 25 <;> by_cases hb : b.val < 25 <;> simp [ha, hb] at h <;> omega⟩

/-- Ancilla wires: q50–q107. -/
def rAnc : QRegister 58 N where
  wires := ⟨fun j ↦ ⟨50 + j.val, by unfold N; omega⟩, by
    intro a b hab
    have h := congrArg Fin.val hab
    simp only at h
    exact Fin.ext (by omega)⟩

theorem rData_disj_rAnc : rData.DisjointWires rAnc := by
  rw [QRegister.DisjointWires, Set.disjoint_left]
  rintro w ⟨i, rfl⟩ ⟨j, hj⟩
  have h : 50 + j.val = (rData.wires i).val := congrArg Fin.val hj
  have e : (rData.wires i).val = if i.val < 25 then 25 + i.val else i.val - 25 := by
    by_cases hi : i.val < 25
    · simp only [hi, if_true]; show (dite _ _ _ : Wire N).val = _; rw [dif_pos hi]
    · simp only [hi, if_false]; show (dite _ _ _ : Wire N).val = _; rw [dif_neg hi]
  rw [e] at h
  split_ifs at h <;> omega

/-- Data function of the closed pilot program on the data index `x = b + 2^25 · y`:
`b ← ((b ⊕ s·M25) + (y mod 2^23)) mod 2^25`, `s = y[24]`, `y` unchanged. -/
def fLin (x : ℕ) : ℕ :=
  let b := x % 2 ^ 25
  let y := x / 2 ^ 25
  ((b ^^^ (if y.testBit 24 then M25 else 0)) + y % 2 ^ 23) % 2 ^ 25 + 2 ^ 25 * y

/-- **B6 (pilot end point).** The closed program `loaderLin ; b_add_C0 ; correctorLin` is a clean
subroutine in the sense of the library, for the permutation `fLin` of the 50 data bits. -/
theorem linear_closed :
    ∃ f : Equiv.Perm (Fin (2 ^ 50)), (∀ x : Fin (2 ^ 50), (f x : ℕ) = fLin x) ∧
      RealizesCleanSubroutine rData rAnc rData_disj_rAnc (permutationUnitary f)
        programLin.compile := by
  classical
  have hc0inj : ∀ i j : Fin 23, c0W i = c0W j → i = j := by decide +kernel
  have hc0_b : ∀ i : Fin 25, (List.finRange 23).find? (fun j ↦ decide (c0W j = bW i)) = none := by
    decide +kernel
  have hb_b : ∀ i : Fin 25, (List.finRange 25).find? (fun j ↦ decide (bW j = bW i)) = some i := by
    decide +kernel
  have hc0_y : ∀ i : Fin 25, (List.finRange 23).find? (fun j ↦ decide (c0W j = yW i)) = none := by
    decide +kernel
  have hb_y : ∀ i : Fin 25, (List.finRange 25).find? (fun j ↦ decide (bW j = yW i)) = none := by
    decide +kernel
  have hb_A : ∀ j : Fin 58, (List.finRange 25).find? (fun i ↦ decide (bW i = rAnc j)) = none := by
    decide +kernel
  have hc0A : ∀ i : Fin 23, ∃ j : Fin 58, rAnc j = c0W i := by decide +kernel
  have hscA : ∀ i : Fin 6, ∃ j : Fin 58, rAnc j = scratchW i := by decide +kernel
  have hsc_c0 : ∀ i : Fin 6, ∀ j : Fin 23, c0W j ≠ scratchW i := by decide +kernel
  have hy_c0 : ∀ i : Fin 25, ∀ j : Fin 23, c0W j ≠ yW i := by decide +kernel
  have hb_c0 : ∀ i : Fin 25, ∀ j : Fin 23, c0W j ≠ bW i := by decide +kernel
  have hsW : sW = yW 24 := by decide +kernel
  have hrD : ∀ i : Fin 50, rData i =
      if h : i.val < 25 then bW ⟨i.val, h⟩ else yW ⟨i.val - 25, by omega⟩ := by decide +kernel
  have hcover : ∀ w : Wire N, (∃ i, rData i = w) ∨ (∃ j, rAnc j = w) := by decide +kernel
  -- the loader as a CNOT list
  let lc : List (Wire N × Wire N) := List.ofFn fun i : Fin 23 ↦ (yW ⟨i.val, by omega⟩, c0W i)
  have hlc : ∀ p ∈ lc, ∀ p' ∈ lc, p.1 ≠ p'.2 := by
    intro p hp p' hp'
    simp only [lc, List.mem_ofFn] at hp hp'
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hp'
    exact fun h ↦ hy_c0 ⟨i.val, by omega⟩ j h.symm
  have hdseq : ∀ l : List (Wire N × Wire N), (LP1Proof.rseqC l).toDyn (0 : ℕ) =
      dseq (l.map fun p ↦ (RProg.cnot p.1 p.2).toDyn (0 : ℕ)) := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => exact congrArg (DynamicCircuit.seq _) ih
  have hload : loaderLin = (LP1Proof.rseqC lc).toDyn (0 : ℕ) := by
    rw [hdseq]
    simp only [lc, List.map_ofFn]
    rfl
  let pL := (LP1Proof.rseqC lc).perm
  have hLs : SoundF (0 : ℕ) loaderLin (fun β ↦ ∀ j, β (rAnc j) = 0) pL := by
    rw [hload]
    exact sound_weaken (RProg.sound 0 _) fun β _ ↦ LP1Proof.rseqC_valid lc β
  have hL := LP1Proof.realizesCleanOn_of_soundF' hLs
  have hpL : ∀ β w, pL β w = β w + (lc.map fun p ↦ if p.2 = w then β p.1 else 0).sum :=
    LP1Proof.rseqC_perm lc hlc
  have hpL_c0 : ∀ β i, pL β (c0W i) = β (c0W i) + β (yW ⟨i.val, by omega⟩) := by
    intro β i
    rw [hpL]
    refine congrArg (β (c0W i) + ·) ?_
    simp only [lc, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h ↦ hj (hc0inj _ _ h)
    · simp
  have hpL_other : ∀ β w, (∀ i, c0W i ≠ w) → pL β w = β w := by
    intro β w hw
    rw [hpL]
    simp only [lc, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Finset.sum_eq_zero (fun i _ ↦ if_neg (hw i)), add_zero]
  have hpL_y : ∀ β i, pL β (yW i) = β (yW i) := fun β i ↦ hpL_other β _ (fun j ↦ hy_c0 i j)
  have hpL_b : ∀ β i, pL β (bW i) = β (bW i) := fun β i ↦ hpL_other β _ (fun j ↦ hb_c0 i j)
  -- the corrector
  have hcor : ∀ l : List (Fin 23), RealizesWithDebt
      (dseq (l.map fun i ↦ .qIf (fun σ ↦ σ (recVar i) = 1)
        (.circuit (Circuit.Z (yW ⟨i.val, by omega⟩))) .identity))
      (fun _ ↦ True) id (fun v ↦ v = 0)
      (fun σ γ ↦ (l.map fun i ↦
        (if σ (recVar i) = 1 then (1 : ZMod 2) else 0) * γ (yW ⟨i.val, by omega⟩)).sum) noDebt := by
    intro l
    induction l with
    | nil =>
      have h0 := LP1Proof.realizesCleanOn_of_soundF' (v := (0 : ℕ)) (S := fun _ ↦ True)
        (sound_identity (0 : ℕ) (fun _ ↦ True) (Equiv.refl (BitAssignment N)) (fun _ ↦ rfl))
      rw [Equiv.coe_refl] at h0
      refine realizesWithDebt_congr_in h0 ?_
      intro σ β _
      simp [noDebt]
    | cons i l ih =>
      have h1 := LP1Proof.qIfZ_realizes (recVar i) (yW ⟨i.val, by omega⟩)
        (fun σ γ ↦ (l.map fun i ↦
          (if σ (recVar i) = 1 then (1 : ZMod 2) else 0) * γ (yW ⟨i.val, by omega⟩)).sum)
      have h2 := realizesWithDebt_seq h1 ih (fun _ _ ↦ trivial) (fun β β' _ _ h ↦ h)
      have h3 := LP1Proof.realizesWithDebt_mono_wr h2 (W' := fun v ↦ v = 0)
        (fun v hv ↦ by rcases hv with hv | hv; exact hv.elim; exact hv)
      refine realizesWithDebt_congr_in h3 ?_
      intro σ β _
      simp [List.map_cons, List.sum_cons]
  have hC : RealizesWithDebt correctorLin (fun _ ↦ True) id (fun v ↦ v = 0)
      (debt (fun y ↦ y)) noDebt := by
    have h := hcor (List.finRange 23)
    rw [← List.ofFn_eq_map] at h
    refine realizesWithDebt_congr_in h ?_
    intro σ γ _
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    unfold debt
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [recBit]
    congr 1
    unfold regVal
    rw [LP1Proof.sum_testBit 25 (fun j ↦ γ (yW j)) i, dif_pos (by omega)]
    exact (LP1Proof.ite_decide_eq _).symm
  -- valid inputs after the loader
  have hLB : ∀ β, (∀ j, β (rAnc j) = 0) → valid (fun y ↦ y) (pL β) := by
    intro β hβ
    constructor
    · apply Nat.eq_of_testBit_eq
      intro j
      unfold regVal
      rw [Nat.testBit_mod_two_pow, LP1Proof.sum_testBit, LP1Proof.sum_testBit]
      by_cases hj : j < 23
      · rw [dif_pos hj, dif_pos (by omega)]
        simp only [hj, decide_true, Bool.true_and]
        rw [hpL_c0, hpL_y]
        obtain ⟨k, hk⟩ := hc0A ⟨j, hj⟩
        rw [← hk, hβ k, zero_add]
      · rw [dif_neg hj]
        simp [hj]
    · intro j
      rw [hpL_other _ _ (fun i ↦ hsc_c0 j i)]
      obtain ⟨k, hk⟩ := hscA j
      rw [← hk, hβ k]
  have hclose := closes_with (fun y ↦ y) loaderLin correctorLin hL hC hLB
    (fun _ _ ↦ trivial) (fun _ _ _ _ h ↦ h)
  -- the data permutation
  have e25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have key : ∀ A y : ℕ, (A % 2 ^ 25 + 2 ^ 25 * y) / 2 ^ 25 = y ∧
      (A % 2 ^ 25 + 2 ^ 25 * y) % 2 ^ 25 = A % 2 ^ 25 := by
    intro A y
    have h := Nat.mod_lt A (show 0 < 33554432 by norm_num)
    rw [e25]
    constructor <;> omega
  have hfl_lt' : ∀ A y : ℕ, y < 2 ^ 25 → A % 2 ^ 25 + 2 ^ 25 * y < 2 ^ 50 := by
    intro A y hy
    have h := Nat.mod_lt A (show 0 < 33554432 by norm_num)
    rw [e25] at hy ⊢
    rw [show (2 : ℕ) ^ 50 = 1125899906842624 by norm_num]
    omega
  have hdiv : ∀ x : ℕ, x < 2 ^ 50 → x / 2 ^ 25 < 2 ^ 25 := fun x hx ↦
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hx)
  have hfl_lt : ∀ x : Fin (2 ^ 50), fLin x < 2 ^ 50 := fun x ↦
    hfl_lt' _ _ (hdiv x x.isLt)
  have htM : ∀ y : ℕ, (if y.testBit 24 then M25 else 0) < 2 ^ 25 := by
    intro y; split_ifs <;> norm_num [M25]
  have hfl_inj : ∀ x x' : ℕ, x < 2 ^ 50 → x' < 2 ^ 50 → fLin x = fLin x' → x = x' := by
    intro x x' hx hx' he
    unfold fLin at he
    try simp only at he
    have hy : x / 2 ^ 25 = x' / 2 ^ 25 := by
      have := congrArg (· / 2 ^ 25) he
      try simp only at this
      rwa [(key _ _).1, (key _ _).1] at this
    have hA := congrArg (· % 2 ^ 25) he
    try simp only at hA
    rw [(key _ _).2, (key _ _).2, ← hy] at hA
    have hX : x % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0) < 2 ^ 25 :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (by norm_num)) (htM _)
    have hX' : x' % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0) < 2 ^ 25 :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (by norm_num)) (htM _)
    have hxx : x % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0) =
        x' % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0) := by
      have hcancel : ∀ X X' c : ℕ, X < 2 ^ 25 → X' < 2 ^ 25 →
          (X + c) % 2 ^ 25 = (X' + c) % 2 ^ 25 → X = X' := by
        intro X X' c h1 h2 h3
        rw [e25] at h1 h2 h3
        omega
      exact hcancel _ _ _ hX hX' hA
    have hm : x % 2 ^ 25 = x' % 2 ^ 25 := by
      calc x % 2 ^ 25 = (x % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0)) ^^^
            (if (x / 2 ^ 25).testBit 24 then M25 else 0) := by
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = (x' % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0)) ^^^
            (if (x / 2 ^ 25).testBit 24 then M25 else 0) := by rw [hxx]
        _ = x' % 2 ^ 25 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [← Nat.div_add_mod x (2 ^ 25), ← Nat.div_add_mod x' (2 ^ 25), hy, hm]
  let f : Equiv.Perm (Fin (2 ^ 50)) := Equiv.ofBijective (fun x ↦ ⟨fLin x, hfl_lt x⟩)
    (Finite.injective_iff_bijective.mp (fun x x' h ↦
      Fin.ext (hfl_inj x x' x.isLt x'.isLt (congrArg Fin.val h))))
  refine ⟨f, fun x ↦ rfl, ?_⟩
  refine realizesCleanSubroutine_of_cleanOn rData rAnc rData_disj_rAnc hcover f programLin
    (id ∘ g ∘ pL) _ ?_ hclose
  intro β hβ
  have hgA : ∀ j, g (pL β) (rAnc j) = 0 := by
    intro j
    simp only [g, regWrite, hb_A j]
    split
    · simp
    · rename_i hc
      rw [List.find?_eq_none] at hc
      rw [hpL_other _ _ (fun i h ↦ by simpa [h] using hc i (List.mem_finRange i)), hβ j]
  refine ⟨fun j ↦ hgA j, ?_⟩
  have hlocv : ∀ γ : BitAssignment N, ∀ j, (localIdx rData γ).val.testBit j =
      if h : j < 50 then decide (γ (rData ⟨j, h⟩) = 1) else false := by
    intro γ j
    by_cases hj : j < 50
    · rw [dif_pos hj]
      have h1 := basisBits_eq_testBit 50 (localIdx rData γ) ⟨j, hj⟩
      rw [show basisBits 50 (localIdx rData γ) = fun i ↦ γ (rData i) from
        Equiv.apply_symm_apply _ _] at h1
      simp only at h1
      rw [h1]
      cases (localIdx rData γ).val.testBit j <;> simp
    · rw [dif_neg hj]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (localIdx rData γ).isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hgy : ∀ i, g (pL β) (yW i) = β (yW i) := by
    intro i
    simp only [g, regWrite, hc0_y i, hb_y i]
    exact hpL_y β i
  have hgb : ∀ i : Fin 25, g (pL β) (bW i) = if (bNew (pL β)).testBit i then 1 else 0 := by
    intro i
    simp only [g, regWrite, hc0_b i, hb_b i]
  set x := (localIdx rData β).val with hxdef
  have hxt := hlocv β
  have hxb : x % 2 ^ 25 = regVal bW β := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, hxt]
    unfold regVal
    rw [LP1Proof.sum_testBit]
    by_cases hi : i < 25
    · rw [dif_pos hi, dif_pos (by omega), hrD, dif_pos hi]
      simp [hi]
    · rw [dif_neg hi]; simp [hi]
  have hxy : x / 2 ^ 25 = regVal yW β := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, hxt]
    unfold regVal
    rw [LP1Proof.sum_testBit]
    by_cases hi : i < 25
    · rw [dif_pos hi, dif_pos (by omega), hrD, dif_neg (by simp)]
      simp only [Nat.add_sub_cancel]
    · rw [dif_neg hi, dif_neg (by omega)]
  have hv := hLB β hβ
  have hbn : bNew (pL β) =
      ((x % 2 ^ 25 ^^^ (if (x / 2 ^ 25).testBit 24 then M25 else 0)) + x / 2 ^ 25 % 2 ^ 23) %
        2 ^ 25 := by
    unfold bNew
    have hrb : regVal bW (pL β) = regVal bW β := by
      unfold regVal; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpL_b]
    have hry : regVal yW (pL β) = regVal yW β := by
      unfold regVal; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpL_y]
    have hs : (pL β sW).val * M25 = if (x / 2 ^ 25).testBit 24 then M25 else 0 := by
      rw [hxy, hsW, hpL_y]
      unfold regVal
      rw [LP1Proof.sum_testBit 25 (fun j ↦ β (yW j)) 24, dif_pos (by norm_num)]
      rcases bit_cases (β (yW 24)) with h0 | h0
      · have : (⟨24, by norm_num⟩ : Fin 25) = 24 := rfl
        rw [this, h0]; simp
      · have : (⟨24, by norm_num⟩ : Fin 25) = 24 := rfl
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        rw [this, h0]; simp [hv1]
    rw [hrb, hs, hv.1, hry, hxb, hxy]
  apply Fin.ext
  change (localIdx rData (g (pL β))).val = fLin x
  apply Nat.eq_of_testBit_eq
  intro j
  rw [hlocv]
  by_cases hj50 : j < 50
  · rw [dif_pos hj50, hrD]
    by_cases hj : j < 25
    · rw [dif_pos hj, hgb ⟨j, hj⟩]
      have h1 := Nat.testBit_mod_two_pow (fLin x) 25 j
      simp only [hj, decide_true, Bool.true_and] at h1
      rw [← h1]
      unfold fLin
      simp only
      rw [(key _ _).2, ← hbn]
      cases (bNew (pL β)).testBit j <;> simp
    · rw [dif_neg hj, hgy]
      have h1 := Nat.testBit_div_two_pow (n := 25) (fLin x) (j - 25)
      rw [Nat.sub_add_cancel (by omega)] at h1
      rw [← h1]
      unfold fLin
      simp only
      rw [(key _ _).1, hxy]
      unfold regVal
      rw [LP1Proof.sum_testBit, dif_pos (by omega)]
  · rw [dif_neg hj50]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hfl_lt (localIdx rData β))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- **B7 (cost of the pilot).** `T = 4 × 45`, no Toffoli. -/
theorem linear_count : programLin.count PrimitiveGate.T = 4 * 45 ∧
    programLin.count PrimitiveGate.TOFF = 0 := by
  decide +kernel

end BAddC0
end LP1Spec
