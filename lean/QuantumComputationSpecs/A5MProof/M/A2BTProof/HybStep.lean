/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Step soundness of the hybrid simulator against the array simulator. See `HybSound.lean` for the
value semantics.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybSound

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof

/-- the hybrid state `h` describes the simulator state `s` (key `u`, input atoms `bv`) -/
def Inv (u : ℕ) (bv : ℕ → ZMod 2) (M : ℕ) (h : HS) (s : SimSt) : Prop :=
  ∃ V : ℕ → ZMod 2, (∀ i < 25, V i = bv i) ∧ VS u V h.T ∧ Sized 108 M s ∧ s.ok = true ∧
    (∀ w < 108, getW (s.bits (n := 108)) w = evF u V (25 + h.T.length) (get7 h.w w)) ∧
    (∀ w < 128, (get7 h.w w).2 < 2 ^ (25 + h.T.length)) ∧
    (∀ v < M, s.wrt.getD v false = h.wr.testBit v) ∧
    (∀ v < M, s.res.getD v 0 = evF u V (25 + h.T.length) (get8 h.r v)) ∧
    (∀ v < 256, (get8 h.r v).2 < 2 ^ (25 + h.T.length))

theorem gW_self (β : BitAssignment 108) {t : ℕ} (ht : t < 108) (x : ZMod 2) :
    getW (setW β t x) t = x := by
  simp [getW, setW, ht]

theorem gW_ne (β : BitAssignment 108) {t w : ℕ} (x : ZMod 2) (h : w ≠ t) :
    getW (setW β t x) w = getW β w := by
  by_cases hw : w < 108
  · simp [getW, setW, hw, h]
  · simp [getW, hw]

theorem wires_set {u : ℕ} {V : ℕ → ZMod 2} {n : ℕ} {W : T7} {β : BitAssignment 108}
    (hw : ∀ w < 108, getW β w = evF u V n (get7 W w)) {t : ℕ} (ht : t < 108) (f : Form)
    (x : ZMod 2) (hx : x = evF u V n f) :
    ∀ w < 108, getW (setW β t x) w = evF u V n (get7 (set7 W t f) w) := by
  intro w hw'
  rw [get7_set7 _ _ _ _ (by omega) (by omega)]
  by_cases e : w = t
  · subst e
    rw [if_pos rfl, gW_self _ ht, hx]
  · rw [if_neg e, gW_ne _ _ e]
    exact hw w hw'

theorem wf_set7 {W : T7} {B : ℕ} (hw : ∀ w < 128, (get7 W w).2 < B) {t : ℕ} (ht : t < 128)
    {f : Form} (hf : f.2 < B) : ∀ w < 128, (get7 (set7 W t f) w).2 < B := by
  intro w hw'
  rw [get7_set7 _ _ _ _ ht hw']
  split_ifs
  · exact hf
  · exact hw w hw'

theorem wf_set8 {W : T8} {B : ℕ} (hw : ∀ w < 256, (get8 W w).2 < B) {t : ℕ} (ht : t < 256)
    {f : Form} (hf : f.2 < B) : ∀ w < 256, (get8 (set8 W t f) w).2 < B := by
  intro w hw'
  rw [get8_set8 _ _ _ _ ht hw']
  split_ifs
  · exact hf
  · exact hw w hw'

theorem keep_wrt {M : ℕ} {s : SimSt} {wr : ℕ} (hsz : Sized 108 M s)
    (hwr : ∀ v < M, s.wrt.getD v false = wr.testBit v) (i : GInstr)
    (hnw : ∀ v, writes i v = false) : ∀ v < M, (s.step i).wrt.getD v false = wr.testBit v := by
  intro v hv
  rw [step_wrt hsz i hv, hnw v, Bool.or_false]
  exact hwr v hv

theorem keep_res {u : ℕ} {V : ℕ → ZMod 2} {n M : ℕ} {s : SimSt} {r : T8} (hsz : Sized 108 M s)
    (hR : ∀ v < M, s.res.getD v 0 = evF u V n (get8 r v)) (i : GInstr)
    (hnw : ∀ v, writes i v = false) (hph : ∀ v, phv (s.bits (n := 108)) i v = 0) :
    ∀ v < M, (s.step i).res.getD v 0 = evF u V n (get8 r v) := by
  intro v hv
  rw [step_res hsz i hv (hnw v), hph v, ite_self, add_zero]
  exact hR v hv

theorem hpay2_spec {T : List (Form × Form)} {rv fa fc : Form} {j : ℕ}
    (h : hpay2 T rv fa fc j = true) :
    ∃ d, look T j = some d ∧ rv = (0, 2 ^ (25 + j)) ∧ d.1 = fa ∧ d.2 = fc := by
  unfold hpay2 at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨d, hd, Prod.ext h1 h2, Prod.ext h3 h4, Prod.ext h5 h6⟩
  · cases h

theorem two_pow_pos' (n : ℕ) : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n

theorem hpay_sound (u : ℕ) (V : ℕ → ZMod 2) (h h' : HS) (v : ℕ) (fa fc : Form) (xa xc : ZMod 2)
    (hVS : VS u V h.T)
    (hfa : fa.2 < 2 ^ (25 + h.T.length)) (hfc : fc.2 < 2 ^ (25 + h.T.length))
    (ha : xa = evF u V (25 + h.T.length) fa) (hc : xc = evF u V (25 + h.T.length) fc)
    (hv : v < 256) (hRf : ∀ v < 256, (get8 h.r v).2 < 2 ^ (25 + h.T.length))
    (hp : hpay h v fa fc = some h') :
    h'.w = h.w ∧ h'.T = h.T ∧ h'.wr = h.wr ∧
      (∀ v' < 256, (get8 h'.r v').2 < 2 ^ (25 + h.T.length)) ∧
      ∀ v' < 256, evF u V (25 + h.T.length) (get8 h'.r v') =
        evF u V (25 + h.T.length) (get8 h.r v') +
          (if h.wr.testBit v' then (if v = v' then xa * xc else 0) else 0) := by
  unfold hpay at hp
  split_ifs at hp with hw hpure h2
  · -- written, pure product
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hpure
    refine ⟨rfl, rfl, rfl, wf_set8 hRf hv (Nat.xor_lt_two_pow (hRf v hv) (two_pow_pos' _)), ?_⟩
    intro v' hv'
    change evF u V _ (get8 (set8 h.r v _) v') = _
    rw [get8_set8 _ _ _ _ hv hv']
    by_cases e : v' = v
    · subst e
      rw [if_pos rfl, evF_xor, hw, if_pos rfl, if_pos rfl, ha, hc]
      congr 1
      simp only [evF, hpure.1, hpure.2, tbit_and, sev_zero, add_zero]
    · rw [if_neg e]
      simp [show ¬v = v' from fun e' ↦ e e'.symm]
  · -- written, the residual is the product atom
    simp only [Option.some.injEq] at hp
    subst hp
    obtain ⟨d, hd, hrv, hd1, hd2⟩ := hpay2_spec h2
    obtain ⟨hj, hVj, hw1, hw2⟩ := look_spec u V h.T _ d hVS hd
    refine ⟨rfl, rfl, rfl, wf_set8 hRf hv (two_pow_pos' _), ?_⟩
    intro v' hv'
    change evF u V _ (get8 (set8 h.r v fz) v') = _
    rw [get8_set8 _ _ _ _ hv hv']
    by_cases e : v' = v
    · subst e
      rw [if_pos rfl, evF_fz, hw, if_pos rfl, if_pos rfl, hrv, ha, hc]
      rw [hd1] at hw1 hVj
      rw [hd2] at hw2 hVj
      rw [← evF_mono u V hw1 (by omega : 25 + ((get8 h.r v').2.log2 - 25) ≤ 25 + h.T.length),
        ← evF_mono u V hw2 (by omega : 25 + ((get8 h.r v').2.log2 - 25) ≤ 25 + h.T.length)] at hVj
      rw [← hVj]
      simp only [evF, tbit_zero, zero_add, sev_pow]
      rw [if_pos (by omega)]
      exact (zz _).symm
    · rw [if_neg e]
      simp [show ¬v = v' from fun e' ↦ e e'.symm]
  · -- not written: an incoming payment, not tracked
    simp only [Option.some.injEq] at hp
    subst hp
    refine ⟨rfl, rfl, rfl, hRf, ?_⟩
    intro v' hv'
    by_cases e : v = v'
    · subst e
      rw [if_neg hw, add_zero]
    · rw [if_neg e, ite_self, add_zero]

/-- **step soundness** -/
theorem hstep_sound (u : ℕ) (bv : ℕ → ZMod 2) (ones M : ℕ) (hM : M ≤ 256) (hones : tbit ones u = 1)
    (h h' : HS) (s : SimSt) (i : GInstr)
    (hst : hstep ones M h i = some h') (hinv : Inv u bv M h s) : Inv u bv M h' (s.step i) := by
  obtain ⟨V, hb, hVS, hsz, hok, hW, hWf, hwr, hR, hRf⟩ := hinv
  have hbits : (s.step i).bits (n := 108) = bstep (s.bits (n := 108)) i := step_bits hsz.1 i
  have hsz' := step_sized hsz i
  cases i with
  | base k =>
    cases k with
    | r q =>
      simp only [hstep] at hst
      split_ifs at hst with hc
      simp only [Option.some.injEq] at hst
      subst hst
      refine ⟨V, hb, hVS, hsz', ?_, ?_, hWf, keep_wrt hsz hwr _ (fun _ ↦ rfl),
        keep_res hsz hR _ (fun _ ↦ rfl) (fun _ ↦ rfl), hRf⟩
      · refine step_ok_of hsz.1 _ hok ?_ (fun q' w' e ↦ by cases e)
        change getW (s.bits (n := 108)) q = 0
        rw [hW q hc.1, fisz_eq hc.2, evF_fz]
      · intro w hw
        rw [hbits]
        exact hW w hw
    | ccx a b t =>
      simp only [hstep] at hst
      split_ifs at hst with hc
      simp only [Option.some.injEq] at hst
      subst hst
      obtain ⟨ha, hb', ht⟩ := hc
      obtain ⟨V', hag, hVS', hle, htr, hval, hwfp⟩ :=
        hmul_spec u V h (get7 h.w a) (get7 h.w b) hVS (hWf a (by omega)) (hWf b (by omega))
      have hpw : 2 ^ (25 + h.T.length) ≤ 2 ^ (25 + (hmul h (get7 h.w a) (get7 h.w b)).2.length) :=
        Nat.pow_le_pow_right (by omega) hle
      refine ⟨V', fun i hi ↦ (hag i (by omega)).trans (hb i hi), hVS', hsz',
        step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, ?_,
        keep_wrt hsz hwr _ (fun _ ↦ rfl), ?_, ?_⟩
      · rw [hbits]
        exact wires_set (fun w hw ↦ (hW w hw).trans (htr _ (hWf w (by omega))).symm) ht _
          (getW (s.bits (n := 108)) t + getW (s.bits (n := 108)) a * getW (s.bits (n := 108)) b)
          (by rw [evF_xor, htr _ (hWf t (by omega)), hval, hW t ht, hW a ha, hW b hb'])
      · exact wf_set7 (fun w hw ↦ lt_of_lt_of_le (hWf w hw) hpw) (by omega)
          (Nat.xor_lt_two_pow (lt_of_lt_of_le (hWf t (by omega)) hpw) hwfp)
      · exact keep_res hsz (fun v hv ↦ (hR v hv).trans (htr _ (hRf v (by omega))).symm) _
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      · exact fun v hv ↦ lt_of_lt_of_le (hRf v hv) hpw
    | cx c t =>
      simp only [hstep] at hst
      split_ifs at hst with hc
      simp only [Option.some.injEq] at hst
      subst hst
      refine ⟨V, hb, hVS, hsz', step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, ?_,
        keep_wrt hsz hwr _ (fun _ ↦ rfl), keep_res hsz hR _ (fun _ ↦ rfl) (fun _ ↦ rfl), hRf⟩
      · rw [hbits]
        exact wires_set hW hc.2 _
          (getW (s.bits (n := 108)) t + getW (s.bits (n := 108)) c)
          (by rw [evF_xor, hW t hc.2, hW c hc.1])
      · exact wf_set7 hWf (by omega)
          (Nat.xor_lt_two_pow (hWf t (by omega)) (hWf c (by omega)))
    | x q =>
      simp only [hstep] at hst
      split_ifs at hst with hc
      simp only [Option.some.injEq] at hst
      subst hst
      refine ⟨V, hb, hVS, hsz', step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, ?_,
        keep_wrt hsz hwr _ (fun _ ↦ rfl), keep_res hsz hR _ (fun _ ↦ rfl) (fun _ ↦ rfl), hRf⟩
      · rw [hbits]
        exact wires_set hW hc _ (getW (s.bits (n := 108)) q + 1)
          (by rw [evF_xor, hW q hc]; congr 1; simp [evF, hones, sev_zero])
      · exact wf_set7 hWf (by omega) (Nat.xor_lt_two_pow (hWf q (by omega)) (two_pow_pos' _))
    | z q => simp [hstep] at hst
    | cz a c => simp [hstep] at hst
    | hmr q v =>
      simp only [hstep] at hst
      split_ifs at hst with hc
      simp only [Option.some.injEq] at hst
      subst hst
      obtain ⟨hq, hv, hz⟩ := hc
      refine ⟨V, hb, hVS, hsz', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine step_ok_of hsz.1 _ hok trivial ?_
        intro q' w' e hwt
        injection e with e
        injection e with e1 e2
        subst e1 e2
        rw [hwr v hv] at hwt
        rcases hz with hz | hz
        · rw [hz] at hwt; cases hwt
        · rw [hR v hv, fisz_eq hz, evF_fz]
      · rw [hbits]
        exact wires_set hW hq fz 0 (evF_fz u V _).symm
      · exact wf_set7 hWf (by omega) (two_pow_pos' _)
      · intro v' hv'
        rw [step_wrt hsz _ hv', hwr v' hv']
        change _ = (h.wr ||| 2 ^ v).testBit v'
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases e : v = v' <;> simp [writes, e]
      · intro v' hv'
        change _ = evF u V _ (get8 (set8 h.r v (get7 h.w q)) v')
        rw [get8_set8 _ _ _ _ (by omega) (by omega)]
        by_cases e : v' = v
        · subst e
          rw [if_pos rfl, step_res_hmr hsz q hv']
          exact hW q hq
        · rw [if_neg e, step_res hsz _ hv' (by simp [writes]; exact fun e' ↦ e e'.symm)]
          change _ + (if _ then (0 : ZMod 2) else 0) = _
          rw [ite_self, add_zero]
          exact hR v' hv'
      · exact wf_set8 hRf (by omega) (hWf q (by omega))
    | czIf a c v =>
      simp only [hstep] at hst
      split_ifs at hst with hc
      obtain ⟨ha, hcc, hv⟩ := hc
      obtain ⟨e1, e2, e3, hRf', hval⟩ := hpay_sound u V h h' v _ _
        (getW (s.bits (n := 108)) a) (getW (s.bits (n := 108)) c) hVS (hWf a (by omega))
        (hWf c (by omega)) (hW a ha) (hW c hcc) (by omega) hRf hst
      refine ⟨V, hb, by rw [e2]; exact hVS, hsz',
        step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1, e2, hbits]
        exact hW
      · rw [e1, e2]
        exact hWf
      · rw [e3]
        exact keep_wrt hsz hwr _ (fun _ ↦ rfl)
      · intro v' hv'
        rw [e2, hval v' (by omega), step_res hsz _ hv' rfl, hR v' hv', hwr v' hv']
        rfl
      · rw [e2]
        exact hRf'
  | condZ q v =>
    simp only [hstep] at hst
    split_ifs at hst with hc hw
    · simp only [Option.some.injEq] at hst
      subst hst
      refine ⟨V, hb, hVS, hsz', step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, hWf,
        keep_wrt hsz hwr _ (fun _ ↦ rfl), ?_, ?_⟩
      · rw [hbits]
        exact hW
      · intro v' hv'
        change _ = evF u V _ (get8 (set8 h.r v _) v')
        rw [get8_set8 _ _ _ _ (by omega) (by omega), step_res hsz _ hv' rfl, hR v' hv', hwr v' hv']
        by_cases e : v' = v
        · subst e
          rw [if_pos rfl, evF_xor, hw, ← hW q hc.1]
          simp [phv]
        · rw [if_neg e]
          simp [phv, show ¬v = v' from fun e' ↦ e e'.symm]
      · exact wf_set8 hRf (by omega) (Nat.xor_lt_two_pow (hRf v (by omega)) (hWf q (by omega)))
    · simp only [Option.some.injEq] at hst
      subst hst
      refine ⟨V, hb, hVS, hsz', step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, hWf,
        keep_wrt hsz hwr _ (fun _ ↦ rfl), ?_, hRf⟩
      · rw [hbits]
        exact hW
      · intro v' hv'
        rw [step_res hsz _ hv' rfl, hR v' hv', hwr v' hv']
        by_cases e : v = v'
        · subst e
          simp [hw]
        · simp [phv, e]
  | condCZ a c v =>
    simp only [hstep] at hst
    split_ifs at hst with hc
    obtain ⟨ha, hcc, hv⟩ := hc
    obtain ⟨e1, e2, e3, hRf', hval⟩ := hpay_sound u V h h' v _ _
      (getW (s.bits (n := 108)) a) (getW (s.bits (n := 108)) c) hVS (hWf a (by omega))
      (hWf c (by omega)) (hW a ha) (hW c hcc) (by omega) hRf hst
    refine ⟨V, hb, by rw [e2]; exact hVS, hsz',
      step_ok_of hsz.1 _ hok trivial (fun q' w' e ↦ by cases e), ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, e2, hbits]
      exact hW
    · rw [e1, e2]
      exact hWf
    · rw [e3]
      exact keep_wrt hsz hwr _ (fun _ ↦ rfl)
    · intro v' hv'
      rw [e2, hval v' (by omega), step_res hsz _ hv' rfl, hR v' hv', hwr v' hv']
      rfl
    · rw [e2]
      exact hRf'

/-- **run soundness** -/
theorem hrun_sound (u : ℕ) (bv : ℕ → ZMod 2) (ones M : ℕ) (hM : M ≤ 256) (hones : tbit ones u = 1) :
    ∀ (l : List GInstr) (h h' : HS) (s : SimSt), hrun ones M l h = some h' → Inv u bv M h s →
      Inv u bv M h' (l.foldl SimSt.step s)
  | [], h, h', s, hr, hi => by
      simp only [hrun, Option.some.injEq] at hr
      subst hr
      exact hi
  | i :: l, h, h', s, hr, hi => by
      simp only [hrun] at hr
      split at hr
      · rename_i h1 e
        exact hrun_sound u bv ones M hM hones l h1 h' _ hr (hstep_sound u bv ones M hM hones h h1 s i e hi)
      · cases hr

/-- **soundness for a list of chunks** -/
theorem hruns_sound (u : ℕ) (bv : ℕ → ZMod 2) (ones M : ℕ) (hM : M ≤ 256) (hones : tbit ones u = 1) :
    ∀ (cs : List (List GInstr)) (h h' : HS) (s : SimSt), hruns ones M cs h = some h' →
      Inv u bv M h s → Inv u bv M h' (cs.flatten.foldl SimSt.step s)
  | [], h, h', s, hr, hi => by
      simp only [hruns, Option.some.injEq] at hr
      subst hr
      exact hi
  | c :: cs, h, h', s, hr, hi => by
      simp only [hruns] at hr
      split at hr
      · rename_i h1 e
        rw [List.flatten_cons, List.foldl_append]
        exact hruns_sound u bv ones M hM hones cs h1 h' _ hr (hrun_sound u bv ones M hM hones c h h1 s e hi)
      · cases hr

end A2BTProof
