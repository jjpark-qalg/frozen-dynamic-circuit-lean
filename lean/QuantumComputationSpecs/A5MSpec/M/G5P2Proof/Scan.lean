/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

A syntactic **read-before-write scanner** and its soundness against the functional reading
`G5P1Proof.pre` of the incoming debt.

`scan W l` walks the list with the set `W` of already written store variables (a bit mask in `ℕ`, so
that the kernel evaluates it with its built-in naturals): an `HMR q v` adds `v`, a conditional phase
on `v` (inline `CZ … if`, bracketed `Z`, bracketed `CZ`) must find `v` in the set, otherwise the
scan fails. If `scan W l = some W'` then no conditional phase of `l` reads a variable outside `W`
before it is written in `l`; hence `pre l v β = 0` for every `v ∉ W` (`scan_pre`), and with `W = 0`
the incoming debt `extDebt l` is `noDebt` (`extDebt_eq_noDebt`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Func

@[expose] public section

namespace G5P2Proof

open LP1Spec G5P1Spec G5P1Proof

variable {n : ℕ}

/-- One instruction of the scanner. -/
def sstep (W : ℕ) : GInstr → Option ℕ
  | .base (.hmr _ v) => some (W ||| 2 ^ v)
  | .base (.czIf _ _ v) => if W.testBit v then some W else none
  | .condZ _ v => if W.testBit v then some W else none
  | .condCZ _ _ v => if W.testBit v then some W else none
  | _ => some W

/-- The scanner: final written-set, or `none` if a variable is read before it is written. -/
def scan : ℕ → List GInstr → Option ℕ
  | W, [] => some W
  | W, i :: l => (sstep W i).bind fun W' ↦ scan W' l

theorem scan_append (W : ℕ) (a b : List GInstr) :
    scan W (a ++ b) = (scan W a).bind fun W' ↦ scan W' b := by
  induction a generalizing W with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, scan]
    cases h : sstep W i with
    | none => rfl
    | some W1 => simpa using ih W1

/-- Chaining two scanned pieces. -/
theorem scan_append_some {W W1 W2 : ℕ} {a b : List GInstr} (ha : scan W a = some W1)
    (hb : scan W1 b = some W2) : scan W (a ++ b) = some W2 := by
  rw [scan_append, ha]; exact hb

/-- The scanner over a list of parts. -/
def scanL : ℕ → List (List GInstr) → Option ℕ
  | W, [] => some W
  | W, x :: L => (scan W x).bind fun W' ↦ scanL W' L

theorem scan_flatten : ∀ (L : List (List GInstr)) (W : ℕ), scan W L.flatten = scanL W L
  | [], _ => rfl
  | x :: L, W => by
    rw [List.flatten_cons, scan_append, scanL]
    cases scan W x with
    | none => rfl
    | some W1 => exact scan_flatten L W1

/-- One step of `scanL` with a known result of the first part. -/
theorem scanL_cons {W W1 : ℕ} {x : List GInstr} (L : List (List GInstr))
    (h : scan W x = some W1) : scanL W (x :: L) = scanL W1 L := by
  rw [scanL, h]; rfl

theorem sstep_sound {W W1 : ℕ} {i : GInstr} (h : sstep W i = some W1) {v : ℕ}
    (hv : W.testBit v = false) :
    writes i v = true ∨ ((∀ β : BitAssignment n, phv β i v = 0) ∧ W1.testBit v = false) := by
  rcases i with (_ | _ | _ | _ | _ | _ | ⟨q, w⟩ | ⟨a, c, w⟩) | ⟨q, w⟩ | ⟨a, c, w⟩
  case base.hmr =>
    by_cases hw : w = v
    · left; simp [writes, hw]
    · right
      simp only [sstep, Option.some.injEq] at h
      subst h
      refine ⟨fun β ↦ rfl, ?_⟩
      rw [Nat.testBit_or, hv, Nat.testBit_two_pow]
      simp [hw]
  case base.czIf =>
    right
    simp only [sstep] at h
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun β ↦ ?_, hv⟩
      have : w ≠ v := by rintro rfl; rw [hv] at hw; cases hw
      simp [phv, this]
    · cases h
  case condZ =>
    right
    simp only [sstep] at h
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun β ↦ ?_, hv⟩
      have : w ≠ v := by rintro rfl; rw [hv] at hw; cases hw
      simp [phv, this]
    · cases h
  case condCZ =>
    right
    simp only [sstep] at h
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun β ↦ ?_, hv⟩
      have : w ≠ v := by rintro rfl; rw [hv] at hw; cases hw
      simp [phv, this]
    · cases h
  all_goals
    right
    simp only [sstep, Option.some.injEq] at h
    subst h
    exact ⟨fun β ↦ rfl, hv⟩

/-- **Soundness of the scanner**: a variable outside the start set has no phase value before its
first write. -/
theorem scan_pre : ∀ (l : List GInstr) (W W' : ℕ), scan W l = some W' → ∀ v : ℕ,
    W.testBit v = false → ∀ β : BitAssignment n, pre l v β = 0 := by
  intro l
  induction l with
  | nil => intro W W' _ v _ β; rfl
  | cons i l ih =>
    intro W W' h v hv β
    simp only [scan] at h
    cases h1 : sstep W i with
    | none => rw [h1] at h; cases h
    | some W1 =>
      rw [h1] at h
      rcases sstep_sound (n := n) h1 hv with hw | ⟨hp, hv1⟩
      · simp [pre, hw]
      · simp only [pre, hp β, zero_add, ih W1 W' h v hv1, ite_self]

/-- **No read before write ⇒ no incoming debt.** -/
theorem extDebt_eq_noDebt (l : List GInstr) {W' : ℕ} (h : scan 0 l = some W') :
    extDebt (n := n) l = noDebt := by
  funext σ β
  simp only [extDebt, noDebt]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  rw [ext_eq_pre l β (List.mem_range.mp hv), scan_pre l 0 W' h v (Nat.zero_testBit v) β]
  simp

end G5P2Proof

#print axioms G5P2Proof.scan_pre
#print axioms G5P2Proof.extDebt_eq_noDebt
