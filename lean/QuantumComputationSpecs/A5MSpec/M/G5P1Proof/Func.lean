/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

A **functional** (list-recursive, suffix-style) reading of the array simulator `G5P1Spec.simG`, and
the facts linking the two.

* `bstep`/`brun` — the classical map; `pre l v β` — the phase values on `v` before the first write
  of `v` in `l` (read along the run from `β`); `VF out l β` — validity, stated head-first: at every
  `HMR q v` the measured value equals the remaining debt of the suffix (`pre` of the suffix, plus
  `out v` of the final state if `v` is not written again).
* `runG_eq`, `validG_VF`, `extDebt_eq`: the array simulator computes exactly these.
* `brun_inj`: the classical map is injective on `VF` (well-formed lists).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Sim

@[expose] public section

namespace G5P1Proof

open LP1Spec G5P1Spec

variable {n : ℕ}

/-! ## Array helpers -/

theorem getD_set! {α : Type} (a : Array α) (i j : ℕ) (x d : α) :
    (a.set! i x).getD j d = if i = j ∧ i < a.size then x else a.getD j d := by
  simp only [Array.set!, Array.getD]
  by_cases h : i = j <;> by_cases hi : i < a.size <;> simp_all

theorem size_set! {α : Type} (a : Array α) (i : ℕ) (x : α) : (a.set! i x).size = a.size := by
  simp [Array.set!]

theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have : x = x + y + y := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [this, h, zero_add]

theorem zmod2_eq_add_of_add_eq {x y z : ZMod 2} (h : x + y = z) : x = y + z := by
  rw [← h, add_comm x y, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-! ## Functional semantics -/

/-- Set wire `k` (no-op outside the wire range). -/
def setW (β : BitAssignment n) (k : ℕ) (x : ZMod 2) : BitAssignment n :=
  fun i ↦ if i.val = k then x else β i

/-- Classical action of one instruction. -/
def bstep (β : BitAssignment n) : GInstr → BitAssignment n
  | .base (.ccx a b t) => setW β t (getW β t + getW β a * getW β b)
  | .base (.cx c t) => setW β t (getW β t + getW β c)
  | .base (.x q) => setW β q (getW β q + 1)
  | .base (.hmr q _) => setW β q 0
  | _ => β

/-- Classical run. -/
def brun : List GInstr → BitAssignment n → BitAssignment n
  | [], β => β
  | i :: l, β => brun l (bstep β i)

/-- Phase value of one instruction on variable `v`. -/
def phv (β : BitAssignment n) : GInstr → ℕ → ZMod 2
  | .base (.czIf a c w), v => if w = v then getW β a * getW β c else 0
  | .condZ q w, v => if w = v then getW β q else 0
  | .condCZ a c w, v => if w = v then getW β a * getW β c else 0
  | _, _ => 0

/-- Does the instruction write (`HMR`) variable `v`? -/
def writes : GInstr → ℕ → Bool
  | .base (.hmr _ w), v => w == v
  | _, _ => false

/-- Phase values on `v` before the first write of `v`. -/
def pre : List GInstr → ℕ → BitAssignment n → ZMod 2
  | [], _, _ => 0
  | i :: l, v, β => if writes i v then 0 else phv β i v + pre l v (bstep β i)

/-- Local domain condition. -/
def lok (β : BitAssignment n) : GInstr → Prop
  | .base (.r q) => getW β q = 0
  | .base (.z _) => False
  | .base (.cz _ _) => False
  | _ => True

/-- The measurement condition of an `HMR` followed by `l`. -/
def hcond (out : ℕ → BitAssignment n → ZMod 2) (l : List GInstr) (β : BitAssignment n) :
    GInstr → Prop
  | .base (.hmr q v) =>
      getW β q = pre l v (setW β q 0) + (if v ∈ hmrVars l then 0 else out v (brun l (setW β q 0)))
  | _ => True

/-- Validity, head first. -/
def VF (out : ℕ → BitAssignment n → ZMod 2) : List GInstr → BitAssignment n → Prop
  | [], _ => True
  | i :: l, β => lok β i ∧ hcond out l β i ∧ VF out l (bstep β i)

theorem hmrVars_cons (i : GInstr) (l : List GInstr) :
    hmrVars (i :: l) = (match i with
      | .base (.hmr _ v) => v :: hmrVars l
      | _ => hmrVars l) := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [hmrVars, List.filterMap_cons]

theorem condVars_cons (i : GInstr) (l : List GInstr) :
    condVars (i :: l) = (match i with
      | .base (.czIf _ _ v) => v :: condVars l
      | .condZ _ v => v :: condVars l
      | .condCZ _ _ v => v :: condVars l
      | _ => condVars l) := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp [condVars, List.filterMap_cons]

theorem writes_false_of_not_mem {i : GInstr} {l : List GInstr} {v : ℕ}
    (h : v ∉ hmrVars (i :: l)) : writes i v = false := by
  cases i with
  | base k =>
    cases k with
    | hmr q w =>
      simp only [writes, beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      simp [hmrVars_cons] at h
    | _ => rfl
  | _ => rfl

theorem mem_hmrVars_cons_of_mem {i : GInstr} {l : List GInstr} {v : ℕ} (h : v ∈ hmrVars l) :
    v ∈ hmrVars (i :: l) := by
  rw [hmrVars_cons]
  cases i with
  | base k => cases k <;> simp [h]
  | _ => exact h

theorem mem_hmrVars_of_cons {i : GInstr} {l : List GInstr} {v : ℕ} (h : v ∈ hmrVars (i :: l))
    (hw : writes i v = false) : v ∈ hmrVars l := by
  rw [hmrVars_cons] at h
  cases i with
  | base k =>
    cases k with
    | hmr q w =>
      simp only [writes, beq_eq_false_iff_ne, ne_eq] at hw
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact absurd rfl hw
      · exact h
    | _ => exact h
  | _ => exact h

/-! ## The array simulator, step by step -/

/-- Array sizes of a simulator state. -/
def Sized (n M : ℕ) (s : SimSt) : Prop :=
  s.st.size = n ∧ s.wrt.size = M ∧ s.ext.size = M ∧ s.res.size = M

theorem bit_eq {s : SimSt} (hs : s.st.size = n) (k : ℕ) :
    s.bit k = getW (s.bits (n := n)) k := by
  unfold SimSt.bit getW SimSt.bits
  by_cases hk : k < n
  · simp [hk]
  · simp only [hk, dite_false]
    simp only [Array.getD, hs, hk, dite_false]

theorem pay_sized {M : ℕ} {s : SimSt} (hs : Sized n M s) (v : ℕ) (x : ZMod 2) :
    Sized n M (s.pay v x) := by
  unfold SimSt.pay; split <;> simp [Sized, size_set!] at * <;> tauto

theorem step_sized {M : ℕ} {s : SimSt} (hs : Sized n M s) (i : GInstr) :
    Sized n M (s.step i) := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
    first
      | exact pay_sized hs _ _
      | (simp only [SimSt.step, Sized, size_set!] at *; tauto)

theorem bits_setst (s : SimSt) (hs : s.st.size = n) (k : ℕ) (x : ZMod 2) :
    (fun i : Fin n ↦ (s.st.set! k x).getD i.val 0) = setW (s.bits (n := n)) k x := by
  funext i
  rw [getD_set!, setW, hs]
  by_cases hk : k = i.val
  · subst hk; simp
  · simp [hk, Ne.symm hk, SimSt.bits]

theorem pay_bits (s : SimSt) (v : ℕ) (x : ZMod 2) : (s.pay v x).st = s.st := by
  unfold SimSt.pay; split <;> rfl

theorem step_bits {s : SimSt} (hs : s.st.size = n) (i : GInstr) :
    (s.step i).bits (n := n) = bstep (s.bits (n := n)) i := by
  cases i with
  | base k =>
    cases k with
    | ccx a b t =>
      show (fun i : Fin n ↦ (s.st.set! t _).getD i.val 0) = _
      rw [bits_setst s hs]; simp only [bit_eq hs]; rfl
    | cx c t =>
      show (fun i : Fin n ↦ (s.st.set! t _).getD i.val 0) = _
      rw [bits_setst s hs]; simp only [bit_eq hs]; rfl
    | x q =>
      show (fun i : Fin n ↦ (s.st.set! q _).getD i.val 0) = _
      rw [bits_setst s hs]; simp only [bit_eq hs]; rfl
    | hmr q w =>
      show (fun i : Fin n ↦ (s.st.set! q _).getD i.val 0) = _
      rw [bits_setst s hs]; rfl
    | czIf a c w =>
      show (fun i : Fin n ↦ (s.pay w _).st.getD i.val 0) = _
      rw [pay_bits]; rfl
    | _ => rfl
  | condZ q w =>
    show (fun i : Fin n ↦ (s.pay w _).st.getD i.val 0) = _
    rw [pay_bits]; rfl
  | condCZ a c w =>
    show (fun i : Fin n ↦ (s.pay w _).st.getD i.val 0) = _
    rw [pay_bits]; rfl

theorem step_st_size {s : SimSt} (hs : s.st.size = n) (i : GInstr) : (s.step i).st.size = n := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
    simp [SimSt.step, size_set!, pay_bits, hs]

theorem step_wrt {M : ℕ} {s : SimSt} (hs : Sized n M s) (i : GInstr) {v : ℕ} (hv : v < M) :
    (s.step i).wrt.getD v false = (s.wrt.getD v false || writes i v) := by
  rcases i with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;>
    simp only [SimSt.step, writes, Bool.or_false] <;>
    try (unfold SimSt.pay; split <;> rfl)
  rename_i q w
  rw [getD_set!, hs.2.1]
  by_cases hw : w = v
  · subst hw; simp [hv]
  · simp [hw]

theorem pay_ext {M : ℕ} {s : SimSt} (hs : Sized n M s) (w : ℕ) (x : ZMod 2) {v : ℕ}
    (hv : v < M) :
    (s.pay w x).ext.getD v 0 =
      s.ext.getD v 0 + (if s.wrt.getD v false then 0 else if w = v then x else 0) := by
  unfold SimSt.pay
  by_cases hw : w = v
  · subst hw
    by_cases h : s.wrt.getD w false = true
    · simp [h]
    · simp only [h, if_false, Bool.false_eq_true]
      rw [getD_set!, hs.2.2.1]; simp [hv]
  · split
    · simp [hw]
    · rw [getD_set!]; simp [hw]

theorem pay_res {M : ℕ} {s : SimSt} (hs : Sized n M s) (w : ℕ) (x : ZMod 2) {v : ℕ}
    (hv : v < M) :
    (s.pay w x).res.getD v 0 =
      s.res.getD v 0 + (if s.wrt.getD v false then (if w = v then x else 0) else 0) := by
  unfold SimSt.pay
  by_cases hw : w = v
  · subst hw
    by_cases h : s.wrt.getD w false = true
    · simp only [h, if_true]
      rw [getD_set!, hs.2.2.2]; simp [hv]
    · simp [h]
  · split
    · rw [getD_set!]; simp [hw]
    · simp [hw]

theorem pay_wrt (s : SimSt) (w : ℕ) (x : ZMod 2) : (s.pay w x).wrt = s.wrt := by
  unfold SimSt.pay; split <;> rfl

theorem pay_ok (s : SimSt) (w : ℕ) (x : ZMod 2) : (s.pay w x).ok = s.ok := by
  unfold SimSt.pay; split <;> rfl

theorem step_ext {M : ℕ} {s : SimSt} (hs : Sized n M s) (i : GInstr) {v : ℕ} (hv : v < M) :
    (s.step i).ext.getD v 0 = s.ext.getD v 0 +
      (if s.wrt.getD v false || writes i v then 0 else phv (s.bits (n := n)) i v) := by
  cases i with
  | base k =>
    cases k with
    | czIf a c w =>
      simp only [SimSt.step]
      rw [pay_ext hs _ _ hv, bit_eq hs.1, bit_eq hs.1]
      by_cases h : s.wrt.getD v false = true <;> simp [h, phv, writes]
    | _ => simp [SimSt.step, phv, writes]
  | condZ q w =>
    simp only [SimSt.step]
    rw [pay_ext hs _ _ hv, bit_eq hs.1]
    by_cases h : s.wrt.getD v false = true <;> simp [h, phv, writes]
  | condCZ a c w =>
    simp only [SimSt.step]
    rw [pay_ext hs _ _ hv, bit_eq hs.1, bit_eq hs.1]
    by_cases h : s.wrt.getD v false = true <;> simp [h, phv, writes]

theorem step_res {M : ℕ} {s : SimSt} (hs : Sized n M s) (i : GInstr) {v : ℕ} (hv : v < M)
    (hw : writes i v = false) :
    (s.step i).res.getD v 0 = s.res.getD v 0 +
      (if s.wrt.getD v false then phv (s.bits (n := n)) i v else 0) := by
  cases i with
  | base k =>
    cases k with
    | hmr q w =>
      simp only [writes, beq_eq_false_iff_ne, ne_eq] at hw
      simp only [SimSt.step]
      rw [getD_set!]; simp [hw, phv]
    | czIf a c w =>
      simp only [SimSt.step]
      rw [pay_res hs _ _ hv, bit_eq hs.1, bit_eq hs.1]; simp [phv]
    | _ => simp [SimSt.step, phv]
  | condZ q w =>
    simp only [SimSt.step]
    rw [pay_res hs _ _ hv, bit_eq hs.1]; simp [phv]
  | condCZ a c w =>
    simp only [SimSt.step]
    rw [pay_res hs _ _ hv, bit_eq hs.1, bit_eq hs.1]; simp [phv]

theorem step_res_hmr {M : ℕ} {s : SimSt} (hs : Sized n M s) (q : ℕ) {v : ℕ} (hv : v < M) :
    (s.step (.base (.hmr q v))).res.getD v 0 = getW (s.bits (n := n)) q := by
  simp only [SimSt.step]
  rw [getD_set!, hs.2.2.2, bit_eq hs.1]; simp [hv]

theorem step_ok {s : SimSt} (hs : s.st.size = n) (i : GInstr) (h : (s.step i).ok = true) :
    s.ok = true ∧ lok (s.bits (n := n)) i ∧
      (∀ q w, i = .base (.hmr q w) → s.wrt.getD w false = true → s.res.getD w 0 = 0) := by
  cases i with
  | base k =>
    cases k with
    | r q =>
      simp only [SimSt.step, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨h.1, ?_, fun q w hi ↦ by cases hi⟩
      simp only [lok]; rw [← bit_eq hs]; exact h.2
    | z q => simp [SimSt.step] at h
    | cz a c => simp [SimSt.step] at h
    | hmr q w =>
      simp only [SimSt.step, Bool.and_eq_true] at h
      refine ⟨h.1, trivial, ?_⟩
      intro q' w' hi hw
      simp only [GInstr.base.injEq, KInstr.hmr.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have := h.2
      simpa [hw] using this
    | ccx a b t => exact ⟨h, trivial, fun q w hi ↦ by cases hi⟩
    | cx c t => exact ⟨h, trivial, fun q w hi ↦ by cases hi⟩
    | x q => exact ⟨h, trivial, fun q w hi ↦ by cases hi⟩
    | czIf a c w =>
      simp only [SimSt.step, pay_ok] at h; exact ⟨h, trivial, fun q w hi ↦ by cases hi⟩
  | condZ q w => simp only [SimSt.step, pay_ok] at h; exact ⟨h, trivial, fun q w hi ↦ by cases hi⟩
  | condCZ a c w =>
    simp only [SimSt.step, pay_ok] at h; exact ⟨h, trivial, fun q w hi ↦ by cases hi⟩

theorem step_ok_mono {s : SimSt} (i : GInstr) (h : (s.step i).ok = true) : s.ok = true := by
  cases i with
  | base k =>
    cases k with
    | r q => simp only [SimSt.step, Bool.and_eq_true] at h; exact h.1
    | z q => simp [SimSt.step] at h
    | cz a c => simp [SimSt.step] at h
    | hmr q w => simp only [SimSt.step, Bool.and_eq_true] at h; exact h.1
    | czIf a c w => simpa [SimSt.step, pay_ok] using h
    | _ => exact h
  | condZ q w => simpa [SimSt.step, pay_ok] using h
  | condCZ a c w => simpa [SimSt.step, pay_ok] using h

theorem fold_ok {s : SimSt} (l : List GInstr) (h : (l.foldl SimSt.step s).ok = true) :
    s.ok = true := by
  induction l generalizing s with
  | nil => exact h
  | cons i l ih =>
    exact step_ok_mono i (ih (s := s.step i) h)

theorem fold_bits {s : SimSt} (hs : s.st.size = n) (l : List GInstr) :
    (l.foldl SimSt.step s).bits (n := n) = brun l (s.bits (n := n)) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, brun]
    rw [ih (step_st_size hs i), step_bits hs]

theorem fold_ext {M : ℕ} {s : SimSt} (hs : Sized n M s) (l : List GInstr) {v : ℕ} (hv : v < M) :
    (l.foldl SimSt.step s).ext.getD v 0 = s.ext.getD v 0 +
      (if s.wrt.getD v false then 0 else pre l v (s.bits (n := n))) := by
  induction l generalizing s with
  | nil => simp [pre]
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih (step_sized hs i), step_ext hs i hv, step_wrt hs i hv, step_bits hs.1, pre]
    by_cases hw : s.wrt.getD v false = true
    · simp [hw]
    · by_cases hi : writes i v = true
      · simp [hw, hi]
      · simp only [Bool.not_eq_true] at hw hi
        simp [hw, hi, add_assoc]

theorem fold_res_nw {M : ℕ} {s : SimSt} (hs : Sized n M s) (l : List GInstr) {v : ℕ} (hv : v < M)
    (hnw : v ∉ hmrVars l) :
    (l.foldl SimSt.step s).res.getD v 0 = s.res.getD v 0 +
      (if s.wrt.getD v false then pre l v (s.bits (n := n)) else 0) := by
  induction l generalizing s with
  | nil => simp [pre]
  | cons i l ih =>
    have hi : writes i v = false := writes_false_of_not_mem hnw
    have hnw' : v ∉ hmrVars l := fun h ↦ hnw (mem_hmrVars_cons_of_mem h)
    simp only [List.foldl_cons]
    rw [ih (step_sized hs i) hnw', step_res hs i hv hi, step_wrt hs i hv, step_bits hs.1, pre, hi]
    by_cases hw : s.wrt.getD v false = true <;> simp [hw, add_assoc]

theorem fold_chk {M : ℕ} {s : SimSt} (hs : Sized n M s) (l : List GInstr) {v : ℕ} (hv : v < M)
    (hwr : s.wrt.getD v false = true) (hin : v ∈ hmrVars l)
    (hok : (l.foldl SimSt.step s).ok = true) :
    s.res.getD v 0 + pre l v (s.bits (n := n)) = 0 := by
  induction l generalizing s with
  | nil => simp [hmrVars] at hin
  | cons i l ih =>
    simp only [List.foldl_cons] at hok
    by_cases hi : writes i v = true
    · have hwi : ∃ q, i = .base (.hmr q v) := by
        cases i with
        | base k =>
          cases k with
          | hmr q w => simp only [writes, beq_iff_eq] at hi; exact ⟨q, by rw [hi]⟩
          | _ => simp [writes] at hi
        | _ => simp [writes] at hi
      obtain ⟨q, rfl⟩ := hwi
      have := (step_ok hs.1 _ (fold_ok l hok)).2.2 q v rfl hwr
      simp [pre, writes, this]
    · simp only [Bool.not_eq_true] at hi
      have hin' : v ∈ hmrVars l := mem_hmrVars_of_cons hin hi
      have h1 := ih (step_sized hs i) (by rw [step_wrt hs i hv, hwr]; rfl) hin' hok
      rw [step_res hs i hv hi, step_bits hs.1, hwr, if_pos rfl] at h1
      rw [pre, hi]
      simpa [add_assoc] using h1

theorem fold_VF {M : ℕ} (out : ℕ → BitAssignment n → ZMod 2) {s : SimSt} (hs : Sized n M s)
    (l : List GInstr) (hM : ∀ v ∈ hmrVars l, v < M)
    (hok : (l.foldl SimSt.step s).ok = true)
    (hres : ∀ v ∈ hmrVars l,
      (l.foldl SimSt.step s).res.getD v 0 = out v ((l.foldl SimSt.step s).bits (n := n))) :
    VF out l (s.bits (n := n)) := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih =>
    simp only [List.foldl_cons] at hok hres
    have hs1 := step_sized hs i
    have hM' : ∀ v ∈ hmrVars l, v < M := by
      intro v hv; exact hM v (mem_hmrVars_cons_of_mem hv)
    have hres' : ∀ v ∈ hmrVars l, (l.foldl SimSt.step (s.step i)).res.getD v 0 =
        out v ((l.foldl SimSt.step (s.step i)).bits (n := n)) := by
      intro v hv; exact hres v (mem_hmrVars_cons_of_mem hv)
    have hvf := ih hs1 hM' hok hres'
    rw [step_bits hs.1] at hvf
    obtain ⟨-, hlok, -⟩ := step_ok hs.1 i (fold_ok l hok)
    refine ⟨hlok, ?_, hvf⟩
    cases i with
    | condZ _ _ => trivial
    | condCZ _ _ _ => trivial
    | base k =>
      cases k with
      | hmr q v =>
        simp only [hcond]
        have hvM : v < M := hM v (by simp [hmrVars_cons])
        have hw1 : (s.step (.base (.hmr q v))).wrt.getD v false = true := by
          rw [step_wrt hs _ hvM]; simp [writes]
        have hb1 : (s.step (.base (.hmr q v))).bits (n := n) = setW (s.bits (n := n)) q 0 := by
          rw [step_bits hs.1]; rfl
        by_cases hin : v ∈ hmrVars l
        · have := fold_chk hs1 l hvM hw1 hin hok
          rw [step_res_hmr hs q hvM, hb1] at this
          rw [if_pos hin, add_zero]
          exact zmod2_eq_of_add_eq_zero this
        · have h1 := hres v (by simp [hmrVars_cons])
          rw [fold_res_nw hs1 l hvM hin, hw1, if_pos rfl, step_res_hmr hs q hvM, hb1,
            fold_bits hs1.1, hb1] at h1
          rw [if_neg hin]
          exact zmod2_eq_add_of_add_eq h1
      | _ => trivial

/-! ## Initial state, and the three facts used by the main theorems -/

theorem init_sized (M : ℕ) (β : BitAssignment n) : Sized n M (SimSt.init M β) := by
  simp [Sized, SimSt.init]

theorem init_bits (M : ℕ) (β : BitAssignment n) : (SimSt.init M β).bits (n := n) = β := by
  funext i
  simp [SimSt.bits, SimSt.init, Array.getD]

theorem init_wrt (M v : ℕ) (β : BitAssignment n) : (SimSt.init M β).wrt.getD v false = false := by
  by_cases h : v < M <;> simp [SimSt.init, Array.getD, h]

theorem init_ext (M v : ℕ) (β : BitAssignment n) : (SimSt.init M β).ext.getD v 0 = 0 := by
  by_cases h : v < M <;> simp [SimSt.init, Array.getD, h]

theorem le_foldl_max (L : List ℕ) : ∀ (acc x : ℕ), (x ∈ L ∨ x ≤ acc) → x ≤ L.foldl max acc := by
  induction L with
  | nil => intro acc x h; simpa using h
  | cons y L ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (le_trans h (le_max_left _ _))

theorem lt_varBound_hmr {l : List GInstr} {v : ℕ} (h : v ∈ hmrVars l) : v < varBound l := by
  unfold varBound
  have := le_foldl_max (hmrVars l ++ condVars l) 0 v (Or.inl (List.mem_append_left _ h))
  omega

theorem lt_varBound_cond {l : List GInstr} {v : ℕ} (h : v ∈ condVars l) : v < varBound l := by
  unfold varBound
  have := le_foldl_max (hmrVars l ++ condVars l) 0 v (Or.inl (List.mem_append_right _ h))
  omega

theorem runG_eq (l : List GInstr) : runG (n := n) l = brun l := by
  funext β
  rw [runG, simG, fold_bits (init_sized (varBound l) β).1, init_bits]

theorem validG_VF (l : List GInstr) (out : ℕ → BitAssignment n → ZMod 2) (β : BitAssignment n)
    (h : validG l out β = true) : VF out l β := by
  simp only [validG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := fold_VF out (init_sized (varBound l) β) l (fun v hv ↦ lt_varBound_hmr hv) h.1 h.2
  rwa [init_bits] at this

theorem ext_eq_pre (l : List GInstr) (β : BitAssignment n) {v : ℕ} (hv : v < varBound l) :
    (simG l β).ext.getD v 0 = pre l v β := by
  rw [simG, fold_ext (init_sized _ β) l hv, init_ext, init_wrt, init_bits]
  simp

/-! ## Injectivity of the classical map on valid inputs -/

theorem getW_of_lt (β : BitAssignment n) {k : ℕ} (hk : k < n) : getW β k = β ⟨k, hk⟩ := by
  simp [getW, hk]

theorem setW_off {β β' : BitAssignment n} {k : ℕ} {x x' : ZMod 2}
    (h : setW β k x = setW β' k x') (i : Fin n) (hi : i.val ≠ k) : β i = β' i := by
  have := congrFun h i
  simpa [setW, hi] using this

theorem setW_at {β β' : BitAssignment n} {k : ℕ} {x x' : ZMod 2} (hk : k < n)
    (h : setW β k x = setW β' k x') : x = x' := by
  have := congrFun h ⟨k, hk⟩
  simpa [setW] using this

theorem eq_of_setW {β β' : BitAssignment n} {k : ℕ} {x x' : ZMod 2} (hk : k < n)
    (h : setW β k x = setW β' k x') (hat : getW β k = getW β' k) : β = β' := by
  funext i
  by_cases hi : i.val = k
  · have hi' : i = ⟨k, hk⟩ := Fin.ext hi
    subst hi'
    rw [getW_of_lt β hk, getW_of_lt β' hk] at hat
    exact hat
  · exact setW_off h i hi

theorem getW_off {β β' : BitAssignment n} {k : ℕ} {x x' : ZMod 2}
    (h : setW β k x = setW β' k x') {j : ℕ} (hj : j ≠ k) : getW β j = getW β' j := by
  unfold getW
  split
  · exact setW_off h _ hj
  · rfl

theorem brun_inj (out : ℕ → BitAssignment n → ZMod 2) :
    ∀ (l : List GInstr), wfG n l = true → ∀ β β', VF out l β → VF out l β' →
      brun l β = brun l β' → β = β'
  | [], _, β, β', _, _, h => h
  | i :: l, hwf, β, β', hβ, hβ', h => by
    simp only [wfG, List.all_cons, Bool.and_eq_true] at hwf
    have h1 := brun_inj out l hwf.2 _ _ hβ.2.2 hβ'.2.2 h
    obtain ⟨-, hc, -⟩ := hβ
    obtain ⟨-, hc', -⟩ := hβ'
    cases i with
    | condZ _ _ => exact h1
    | condCZ _ _ _ => exact h1
    | base k =>
      cases k with
      | r _ => exact h1
      | z _ => exact h1
      | cz _ _ => exact h1
      | czIf _ _ _ => exact h1
      | x q =>
        simp only [GInstr.wellFormed, KInstr.wellFormed, decide_eq_true_eq] at hwf
        simp only [bstep] at h1
        refine eq_of_setW hwf.1 h1 ?_
        have := setW_at hwf.1 h1
        simpa using this
      | cx c t =>
        simp only [GInstr.wellFormed, KInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hwf
        simp only [bstep] at h1
        refine eq_of_setW hwf.1.1.2 h1 ?_
        have := setW_at hwf.1.1.2 h1
        rw [getW_off h1 hwf.1.2] at this
        simpa using this
      | ccx a b t =>
        simp only [GInstr.wellFormed, KInstr.wellFormed, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hwf
        simp only [bstep] at h1
        refine eq_of_setW hwf.1.1.1.1.2 h1 ?_
        have := setW_at hwf.1.1.1.1.2 h1
        rw [getW_off h1 hwf.1.1.2, getW_off h1 hwf.1.2] at this
        simpa using this
      | hmr q v =>
        simp only [GInstr.wellFormed, KInstr.wellFormed, decide_eq_true_eq] at hwf
        simp only [bstep] at h1
        refine eq_of_setW hwf.1 h1 ?_
        simp only [hcond] at hc hc'
        rw [hc, hc', h1]

end G5P1Proof
