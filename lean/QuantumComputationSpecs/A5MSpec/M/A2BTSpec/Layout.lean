/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The **fixed register placement** of the circuit and the input/output bit assignments. Definitions,
and facts that follow from the definitions.

The circuit kmx text declares (lines 0–51) `q0..q24` = register `y`, `q25..q49` = register `b`; the
other 58 wires `q50..q107` are work wires. `q0` is the least significant bit of `y`, `q25` of `b`.
The official `arcsinProgram` takes `rData : QRegister (2 * k) n` = "`k` output wires `b` followed by
`k` input wires `y`, matching `finProdFinEquiv`" (`Primitives/Arcsin.lean:105-107`), and
`arcsinTableUnitary z` acts on the basis index `u = b + 2^k · y` (`equalTableAddPerm`,
`splitEqualBasisEquiv`: `u ↦ (u / 2^k, u % 2^k) = (y, b)`). The library's register index is
little-endian (`QRegister.basisBits_extractIndex`, `basisBits_eq_div_mod`: position `i` of a
register is bit `i` of its index). So

* target register `rData`: position `i < 25` ↦ wire `25 + i` (`b`), position `25 + i` ↦ wire `i`
  (`y`);
* workspace register `rAnc`: position `i < 58` ↦ wire `50 + i`.

`inp y b` is the 108-wire bit assignment with `y` on wires 0–24, `b` on wires 25–49 (least
significant bit first) and 0 on the work wires; `inp_rData` says that the target register then reads
exactly the basis index whose split is `(y, b)`, i.e. `b + 2^25 · y`.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
public import QuantumComputationSpecs.A5MSpec.M.G4BrSpec.Valid

@[expose] public section

open Operator

set_option linter.style.longLine false

namespace A2BTSpec

open G5P1Spec (N)
open QuantumComputation.Specs

/-! ## Registers (fixed placement) -/

/-- output register `b`: wires 25–49 (position `i` ↦ wire `25 + i`). -/
def rB : QRegister 25 N := QRegister.block 25 25 (by decide)

/-- input register `y`: wires 0–24 (position `i` ↦ wire `i`). -/
def rY : QRegister 25 N := QRegister.block 0 25 (by decide)

/-- the output wires and the input wires are disjoint. -/
theorem hBY : rB.DisjointWires rY :=
  QRegister.disjoint_comm.mp (QRegister.block_disjoint_of_le 0 25 25 25 (by decide) (by decide) (by decide))

/-- **Target register**, in the official order: the 25 wires of `b` followed by the 25 wires of `y`. -/
def rData : QRegister (2 * 25) N := rB.concat rY hBY

/-- **Workspace register**: the 58 work wires 50–107. -/
def rAnc : QRegister 58 N := QRegister.block 50 58 (by decide)

/-- wire of a target position: `25 + i` for `i < 25` (`b`), `i - 25` otherwise (`y`). -/
theorem rData_val (i : Fin (2 * 25)) :
    (rData i).val = if i.val < 25 then 25 + i.val else i.val - 25 := by
  have key : ∀ j : Fin (25 + 25), (rB.concat rY hBY j).val = if j.val < 25 then 25 + j.val else j.val - 25 := by
    intro j
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) j
    · rw [QRegister.concat_apply_left]
      simp [rB]
    · rw [QRegister.concat_apply_right]
      simp [rY]
  exact key i

/-- wire of a workspace position: `50 + i`. -/
theorem rAnc_val (i : Fin 58) : (rAnc i).val = 50 + i.val := rfl

/-- the target register and the workspace register are disjoint. -/
theorem hdisj : rData.DisjointWires rAnc := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [rData_val, rAnc_val] at hv
  have hi := i.isLt
  split_ifs at hv <;> omega

/-! ## Input / output bit assignments -/

/-- **The 108-wire bit assignment** with the 25-bit code `y` on wires 0–24, `b` on wires 25–49 (least
significant bit first) and 0 on the 58 work wires. -/
def inp (y b : ℕ) : BitAssignment N := fun i ↦
  if i.val < 25 then ((y / 2 ^ i.val % 2 : ℕ) : ZMod 2)
  else if i.val < 50 then ((b / 2 ^ (i.val - 25) % 2 : ℕ) : ZMod 2)
  else 0

/-- the work wires of `inp y b` are 0. -/
theorem inp_rAnc (y b : ℕ) (i : Fin 58) : inp y b (rAnc i) = 0 := by
  have h := rAnc_val i
  simp only [inp]
  rw [if_neg (by omega), if_neg (by omega)]

/-- low bits of `b + 2^25 · y` are the bits of `b`. -/
theorem bit_lo (b y i : ℕ) (hi : i < 25) : (b + 2 ^ 25 * y) / 2 ^ i % 2 = b / 2 ^ i % 2 := by
  have h2 : (2 : ℕ) ^ 25 * y = 2 ^ i * (2 * (2 ^ (24 - i) * y)) := by
    have h3 : (2 : ℕ) ^ 25 = 2 ^ i * (2 * 2 ^ (24 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1
      omega
    rw [h3]
    ring
  rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/-- high bits of `b + 2^25 · y` (`b < 2^25`) are the bits of `y`. -/
theorem bit_hi (b y d : ℕ) (hb : b < 2 ^ 25) : (b + 2 ^ 25 * y) / 2 ^ (25 + d) % 2 = y / 2 ^ d % 2 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- **The placement is the official one**: on `inp y b` the target register reads the basis index whose
official split (`splitEqualBasisEquiv`, the one used by `arcsinTableUnitary`) is `(y, b)`, i.e. the
index `b + 2^25 · y`. -/
theorem inp_rData (y b : Fin (2 ^ 25)) (i : Fin (2 * 25)) :
    inp y.val b.val (rData i) = basisBits (2 * 25) ((splitEqualBasisEquiv 25).symm (y, b)) i := by
  rw [basisBits_eq_div_mod]
  have hval : ((splitEqualBasisEquiv 25).symm (y, b)).val = b.val + 2 ^ 25 * y.val := rfl
  rw [hval]
  have hw := rData_val i
  have hi := i.isLt
  simp only [inp]
  by_cases h : i.val < 25
  · rw [if_pos h] at hw
    rw [if_neg (by omega), if_pos (by omega), hw, Nat.add_sub_cancel_left, bit_lo _ _ _ h]
  · rw [if_neg h] at hw
    rw [if_pos (by omega), hw]
    obtain ⟨d, hd⟩ : ∃ d, i.val = 25 + d := ⟨i.val - 25, by omega⟩
    rw [hd, Nat.add_sub_cancel_left, bit_hi _ _ _ b.isLt]

/-! ## Valid target indices (branch `Valid_`) -/

/-- **Valid target basis indices**: the indices `u = b + 2^25 · y` whose `y` part is a valid input of
the library (`arcsinValidInputs 25`: `|Y| ≤ 2^23`); `b` is arbitrary. -/
def validTarget : Set (Fin (2 ^ (2 * 25))) :=
  {u | (splitEqualBasisEquiv 25 u).1 ∈ arcsinValidInputs 25}

end A2BTSpec
