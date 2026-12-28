/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The block check as a binary tree over the symbolic low bits (no model arithmetic here). Proof-side
file (not part of any statement).

A node covers the magnitudes `A = Aj − st d`, `d < 2^n`, whose model numerator is `X = H + bsum cs
d` (`cs` = the weights of the `n` symbolic bits, low bit first; model output `g = ⌊X / 16⌋`).
* `envOK`: the whole node at once — `X` is bounded by its exact bit-linear envelope (`envLo ≤ 2^15
  bsum cs d + P st d ≤ envHi`), the floor loss by `[0, 15]`, then `anaOK` (4 polynomial checks).
* if `envOK` is false the node is split on its lowest bit (two nodes of `n − 1` bits, stride
  doubled);
* a node with no bits left is one magnitude: exact floor, then `anaOK` (`leafOK`). The split is
  decided by the check itself (`||`), uniformly for every block; no input is treated specially.
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2CGEN.Ana

@[expose] public section

set_option linter.style.longLine false

open QuantumComputation.Specs

namespace LP2Spec.M40.CG

/-- accuracy of one magnitude `A` with model output `A + g` (units `2^-23`, ε = 1/8000000) -/
def Good (A g : ℤ) : Prop :=
  |((A + g : ℤ) : ℝ) / 2 ^ 23 - Real.arcsin ((A : ℝ) / 2 ^ 23)| ≤ 1 / 8000000

/-- bit sum `Σ_e bit_e(d) · c_e`, weights low bit first -/
def bsum : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, d => ((d % 2 : ℕ) : ℤ) * c + bsum cs (d / 2)

/-- lower / upper envelope of `2^15 bsum cs d + P st d` over all `d` -/
def envLo (P : ℤ) : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, st => min 0 (32768 * c + P * st) + envLo P cs (2 * st)
def envHi (P : ℤ) : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, st => max 0 (32768 * c + P * st) + envHi P cs (2 * st)

theorem env_bounds (P : ℤ) : ∀ (cs : List ℤ) (st : ℤ) (d : ℕ), d < 2 ^ cs.length →
    envLo P cs st ≤ 32768 * bsum cs d + P * (st * (d : ℤ)) ∧
    32768 * bsum cs d + P * (st * (d : ℤ)) ≤ envHi P cs st := by
  intro cs
  induction cs with
  | nil =>
    intro st d hd
    have : d = 0 := by simpa using hd
    subst this
    simp [envLo, envHi, bsum]
  | cons c cs ih =>
    intro st d hd
    simp only [List.length_cons, pow_succ] at hd
    have hd' : d / 2 < 2 ^ cs.length := by omega
    obtain ⟨l, h⟩ := ih (2 * st) (d / 2) hd'
    simp only [envLo, envHi, bsum]
    have hdd : (d : ℤ) = ((d % 2 : ℕ) : ℤ) + 2 * ((d / 2 : ℕ) : ℤ) := by omega
    have key : 32768 * (((d % 2 : ℕ) : ℤ) * c + bsum cs (d / 2)) + P * (st * (d : ℤ)) =
        ((d % 2 : ℕ) : ℤ) * (32768 * c + P * st) + (32768 * bsum cs (d / 2) + P * (2 * st * ((d / 2 : ℕ) : ℤ))) := by
      rw [hdd]; push_cast; ring
    rw [key]
    have m1 := min_le_left (0 : ℤ) (32768 * c + P * st)
    have m2 := min_le_right (0 : ℤ) (32768 * c + P * st)
    have m3 := le_max_left (0 : ℤ) (32768 * c + P * st)
    have m4 := le_max_right (0 : ℤ) (32768 * c + P * st)
    rcases Nat.mod_two_eq_zero_or_one d with hb | hb
    · simp only [hb, Nat.cast_zero, zero_mul, zero_add]; constructor <;> linarith
    · simp only [hb, Nat.cast_one, one_mul]; constructor <;> linarith

/-- one magnitude, exact floor -/
def leafOK (Aj H : ℤ) : Bool :=
  anaOK 0 1 Aj (524288 * (Aj + Int.fdiv H 16)) (524288 * (Aj + Int.fdiv H 16)) 0

/-- a whole node through its envelope -/
def envOK (P : ℤ) (cs : List ℤ) (Aj H : ℤ) (st : ℕ) : Bool :=
  anaOK (2 ^ cs.length - 1) st Aj (524288 * Aj + 32768 * H + envHi P cs (st : ℤ))
    (524288 * Aj + 32768 * (H - 15) + envLo P cs (st : ℤ)) ((524288 + P) * (st : ℤ))

/-- the tree check -/
def tchk (P : ℤ) : List ℤ → ℤ → ℤ → ℕ → Bool
  | [], Aj, H, _ => leafOK Aj H
  | c :: cs, Aj, H, st =>
    envOK P (c :: cs) Aj H st || (tchk P cs Aj H (2 * st) && tchk P cs (Aj - (st : ℤ)) (H + c) (2 * st))

theorem leaf_sound (Aj H : ℤ) (h : leafOK Aj H = true) : Good Aj (Int.fdiv H 16) := by
  have := ana_sound 0 1 Aj _ _ 0 h 0 (le_refl _) (Int.fdiv H 16) (by simp) (by simp)
  simpa [Good] using this

theorem env_sound (P : ℤ) (cs : List ℤ) (Aj H : ℤ) (st : ℕ) (h : envOK P cs Aj H st = true)
    (d : ℕ) (hd : d < 2 ^ cs.length) :
    Good (Aj - (st : ℤ) * (d : ℤ)) (Int.fdiv (H + bsum cs d) 16) := by
  obtain ⟨hl, hh⟩ := env_bounds P cs (st : ℤ) d hd
  have hg : Int.fdiv (H + bsum cs d) 16 = (H + bsum cs d) / 16 := Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)
  generalize Int.fdiv (H + bsum cs d) 16 = g at *
  have g1 : 16 * g ≤ H + bsum cs d := by omega
  have g2 : H + bsum cs d ≤ 16 * g + 15 := by omega
  unfold envOK at h
  have hpos : 0 < 2 ^ cs.length := by positivity
  exact ana_sound (2 ^ cs.length - 1) st Aj _ _ _ h d (by omega) g (by linarith) (by linarith)

theorem tchk_sound (P : ℤ) : ∀ (cs : List ℤ) (Aj H : ℤ) (st : ℕ), tchk P cs Aj H st = true →
    ∀ d : ℕ, d < 2 ^ cs.length → Good (Aj - (st : ℤ) * (d : ℤ)) (Int.fdiv (H + bsum cs d) 16) := by
  intro cs
  induction cs with
  | nil =>
    intro Aj H st h d hd
    have : d = 0 := by simpa using hd
    subst this
    simp only [tchk] at h
    have := leaf_sound Aj H h
    simpa [bsum] using this
  | cons c cs ih =>
    intro Aj H st h d hd
    simp only [tchk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · exact env_sound P (c :: cs) Aj H st h d hd
    · have hd' : d / 2 < 2 ^ cs.length := by
        simp only [List.length_cons, pow_succ] at hd; omega
      rcases Nat.mod_two_eq_zero_or_one d with hb0 | hb1
      · have := ih Aj H (2 * st) ha (d / 2) hd'
        have hd2 : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by omega
        have e1 : Aj - ((2 * st : ℕ) : ℤ) * ((d / 2 : ℕ) : ℤ) = Aj - (st : ℤ) * (d : ℤ) := by
          rw [hd2]; push_cast; ring
        have e2 : bsum (c :: cs) d = bsum cs (d / 2) := by simp [bsum, hb0]
        rw [e2, ← e1]; exact this
      · have := ih (Aj - (st : ℤ)) (H + c) (2 * st) hb (d / 2) hd'
        have hd2 : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) + 1 := by omega
        have e1 : Aj - (st : ℤ) - ((2 * st : ℕ) : ℤ) * ((d / 2 : ℕ) : ℤ) = Aj - (st : ℤ) * (d : ℤ) := by
          rw [hd2]; push_cast; ring
        have e2 : H + bsum (c :: cs) d = H + c + bsum cs (d / 2) := by simp [bsum, hb1]; ring
        rw [e2, ← e1]; exact this

/-- fixed low bits `κ` (the first `pre.length` bits) split off -/
theorem bsum_split : ∀ (pre cs : List ℤ) (κ d : ℕ), κ < 2 ^ pre.length →
    bsum (pre ++ cs) (2 ^ pre.length * d + κ) = bsum pre κ + bsum cs d := by
  intro pre
  induction pre with
  | nil =>
    intro cs κ d hκ
    have : κ = 0 := by simpa using hκ
    subst this
    simp [bsum]
  | cons p pre ih =>
    intro cs κ d hκ
    simp only [List.length_cons, pow_succ] at hκ
    have hκ' : κ / 2 < 2 ^ pre.length := by omega
    have e0 : 2 ^ (p :: pre).length * d + κ = 2 * (2 ^ pre.length * d) + κ := by
      simp only [List.length_cons, pow_succ]; ring
    have e1 : (2 * (2 ^ pre.length * d) + κ) % 2 = κ % 2 := by omega
    have e2 : (2 * (2 ^ pre.length * d) + κ) / 2 = 2 ^ pre.length * d + κ / 2 := by omega
    rw [e0]
    simp only [List.cons_append, bsum, e1, e2]
    rw [ih cs (κ / 2) d hκ']
    ring

end LP2Spec.M40.CG
