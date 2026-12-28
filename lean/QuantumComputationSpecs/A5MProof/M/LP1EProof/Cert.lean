/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Column certificates for carry-save additions over atom forms (new, generic). A bag is a list of
weighted forms `(e, f)`, value `Σ 2^e · [f]`. Steps:
* `fa e x p q k`: three forms of weight `e` become `x ⊕ p ⊕ q` (weight `e`) and the carry `k ⊕ x`
  (weight `e + 1`), where atom `k` is `(x ⊕ p)(x ⊕ q)`  (so `k ⊕ x = maj(x, p, q)`);
* `ha e p q k`: two forms become `p ⊕ q` and the carry `k = p q`;
* `xr e p q`: two forms of weight `e` with `m ≤ e + 1` become `p ⊕ q` (valid mod `2^m`).
  `runB_sound`: a successful run keeps the bag value mod `2^m`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1EProof.Common

@[expose] public section

namespace LP1EProof.Cert

open LP1Proof.B1

/-- Certificate steps. -/
inductive St where
  | fa (e : ℕ) (x p q : List ℕ) (k : ℕ)
  | ha (e : ℕ) (p q : List ℕ) (k : ℕ)
  | xr (e : ℕ) (p q : List ℕ)
  deriving DecidableEq

/-- Bags of weighted forms. -/
abbrev Bag := List (ℕ × List ℕ)

/-- Atom `k` is the product of the forms `f`, `g` over earlier atoms. -/
def okAt (T : List AD) (k : ℕ) (f g : List ℕ) : Bool :=
  decide (T[k]? = some (.mul f g)) && (f ++ g).all (· < k)

/-- One checked step. -/
def stepB (T : List AD) (m : ℕ) (b : Bag) : St → Option Bag
  | .fa e x p q k =>
      if (e, x) ∈ b ∧ (e, p) ∈ b.erase (e, x) ∧ (e, q) ∈ (b.erase (e, x)).erase (e, p) ∧
          okAt T k (fx x p) (fx x q) = true then
        some (((b.erase (e, x)).erase (e, p)).erase (e, q) ++ [(e, fx (fx x p) q), (e + 1, tog k x)])
      else none
  | .ha e p q k =>
      if (e, p) ∈ b ∧ (e, q) ∈ b.erase (e, p) ∧ okAt T k p q = true then
        some ((b.erase (e, p)).erase (e, q) ++ [(e, fx p q), (e + 1, [k])])
      else none
  | .xr e p q =>
      if (e, p) ∈ b ∧ (e, q) ∈ b.erase (e, p) ∧ m ≤ e + 1 then
        some ((b.erase (e, p)).erase (e, q) ++ [(e, fx p q)])
      else none

/-- Checked run. -/
def runB (T : List AD) (m : ℕ) : List St → Bag → Option Bag
  | [], b => some b
  | s :: ss, b =>
      match stepB T m b s with
      | some b' => runB T m ss b'
      | none => none

/-- Value of a bag. -/
def Vb (T : List AD) (β : BitAssignment 108) (b : Bag) : ℕ :=
  (b.map fun ef ↦ 2 ^ ef.1 * (fev T β ef.2).val).sum

theorem Vb_append (T : List AD) (β : BitAssignment 108) (b c : Bag) :
    Vb T β (b ++ c) = Vb T β b + Vb T β c := by
  simp [Vb]

theorem Vb_cons (T : List AD) (β : BitAssignment 108) (a : ℕ × List ℕ) (b : Bag) :
    Vb T β (a :: b) = 2 ^ a.1 * (fev T β a.2).val + Vb T β b := by
  simp [Vb]

theorem Vb_nil (T : List AD) (β : BitAssignment 108) : Vb T β [] = 0 := rfl

theorem Vb_erase (T : List AD) (β : BitAssignment 108) (b : Bag) (a : ℕ × List ℕ) (h : a ∈ b) :
    Vb T β b = 2 ^ a.1 * (fev T β a.2).val + Vb T β (b.erase a) := by
  unfold Vb
  rw [((List.perm_cons_erase h).map _).sum_eq]
  simp

theorem Vb_perm (T : List AD) (β : BitAssignment 108) {b c : Bag} (h : b.Perm c) :
    Vb T β b = Vb T β c := by
  unfold Vb; exact (h.map _).sum_eq

theorem okAt_val (T : List AD) (β : BitAssignment 108) (k : ℕ) (f g : List ℕ)
    (h : okAt T k f g = true) : av T β k = fev T β f * fev T β g := by
  simp only [okAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [av_spec T β k _ h.1 (fun j hj ↦ by simpa using h.2 j hj)]
  rfl

theorem id_fa : ∀ x p q : ZMod 2,
    x.val + p.val + q.val = (x + p + q).val + 2 * ((x + p) * (x + q) + x).val := by decide

theorem id_ha : ∀ p q : ZMod 2, p.val + q.val = (p + q).val + 2 * (p * q).val := by decide

theorem stepB_sound (T : List AD) (m : ℕ) (β : BitAssignment 108) (b b' : Bag) (s : St)
    (h : stepB T m b s = some b') : Vb T β b' % 2 ^ m = Vb T β b % 2 ^ m := by
  cases s with
  | fa e x p q k =>
    simp only [stepB] at h
    split_ifs at h with hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have hk := okAt_val T β k _ _ h4
    rw [Vb_erase T β b _ h1, Vb_erase T β _ _ h2, Vb_erase T β _ _ h3, Vb_append]
    rw [Vb_cons, Vb_cons, Vb_nil]
    rw [fev_fx, fev_fx, fev_tog, hk, fev_fx, fev_fx]
    have := id_fa (fev T β x) (fev T β p) (fev T β q)
    have h2 := congrArg (fun t ↦ 2 ^ e * t) this
    simp only [mul_add] at h2
    congr 1
    simp only [pow_succ]
    ring_nf at h2 ⊢
    linarith
  | ha e p q k =>
    simp only [stepB] at h
    split_ifs at h with hc
    obtain ⟨h1, h2, h4⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    have hk := okAt_val T β k _ _ h4
    rw [Vb_erase T β b _ h1, Vb_erase T β _ _ h2, Vb_append]
    rw [Vb_cons, Vb_cons, Vb_nil]
    have hk' : fev T β [k] = fev T β p * fev T β q := by simp [fev, hk]
    rw [fev_fx, hk']
    have := id_ha (fev T β p) (fev T β q)
    have h2 := congrArg (fun t ↦ 2 ^ e * t) this
    simp only [mul_add] at h2
    congr 1
    simp only [pow_succ]
    ring_nf at h2 ⊢
    linarith
  | xr e p q =>
    simp only [stepB] at h
    split_ifs at h with hc
    obtain ⟨h1, h2, hm⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    rw [Vb_erase T β b _ h1, Vb_erase T β _ _ h2, Vb_append]
    rw [Vb_cons, Vb_nil]
    rw [fev_fx]
    have := id_ha (fev T β p) (fev T β q)
    have hdvd : 2 ^ m ∣ 2 ^ (e + 1) := Nat.pow_dvd_pow 2 hm
    obtain ⟨c, hc⟩ := hdvd
    generalize Vb T β ((b.erase (e, p)).erase (e, q)) = R
    have e1 : 2 ^ e * (fev T β p).val + (2 ^ e * (fev T β q).val + R) =
        (R + 2 ^ e * (fev T β p + fev T β q).val) + 2 ^ m * (c * (fev T β p * fev T β q).val) := by
      rw [← mul_assoc, ← hc]
      have h2 := congrArg (fun t ↦ 2 ^ e * t) this
      simp only [mul_add] at h2
      simp only [pow_succ]
      ring_nf at h2 ⊢
      linarith
    simp only [add_zero]
    rw [e1, Nat.add_mul_mod_self_left]

theorem runB_sound (T : List AD) (m : ℕ) (β : BitAssignment 108) :
    ∀ (ss : List St) (b b' : Bag), runB T m ss b = some b' → Vb T β b' % 2 ^ m = Vb T β b % 2 ^ m
  | [], b, b', h => by simp only [runB, Option.some.injEq] at h; subst h; rfl
  | s :: ss, b, b', h => by
    simp only [runB] at h
    split at h
    · rename_i b₁ hb
      rw [runB_sound T m β ss b₁ b' h, stepB_sound T m β b b₁ s hb]
    · simp at h

end LP1EProof.Cert
