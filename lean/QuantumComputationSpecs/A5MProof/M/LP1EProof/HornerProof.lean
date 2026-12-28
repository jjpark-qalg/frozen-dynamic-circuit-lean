/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of E5 (`horner_inner_fwd` clean realization) for the copied definitions `LP1EProof.D.Horner`.
Method: (a) `HornerSyn.translate_eq` (`rfl`); (b) the checked symbolic run `HornerRun.run_codes`
(L-P1 `runC`, reused unchanged) gives the `okL` check and every output wire as an affine form over
the atom table; (c) the column certificates `HornerCert.cert1..4` (generic checker
`Cert.runB_sound`) turn the output forms of `lo` and `hi` into the arithmetic of `Horner.g`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1EProof.HornerCert

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1EProof.HornerP

open LP1Spec LP1Proof LP1Proof.B1 LP1EProof LP1EProof.Cert LP1EProof.RegW LP1EProof.D
  LP1EProof.D.Horner LP1ESpec.Horner

/-! ## Table and states -/

theorem HT_inp : ∀ w < 108, HT[w]? = some (.inp w) := by decide +kernel

theorem HT_one : HT[108]? = some .one := by decide +kernel

theorem av_inp (β : BitAssignment 108) (w : ℕ) (hw : w < 108) : av HT β w = β ⟨w, hw⟩ := by
  rw [av_spec HT β w _ (HT_inp w hw) (by simp [AD.idx])]
  simp [dv, hw]

theorem av_one (β : BitAssignment 108) : av HT β 108 = 1 := by
  rw [av_spec HT β 108 _ HT_one (by simp [AD.idx])]
  rfl

theorem fev_single (β : BitAssignment 108) (w : Fin 108) : fev HT β [w.val] = β w := by
  simp [fev, av_inp β w.val w.isLt]

theorem fev_nat (β : BitAssignment 108) (w : ℕ) (hw : w < 108) : fev HT β [w] = β ⟨w, hw⟩ :=
  fev_single β ⟨w, hw⟩

theorem wq_eq' (k : ℕ) (h : k < 108) : wq k = ⟨k, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

theorem gs_hs0 : ∀ w : Fin 108, gs hs0 w.val = if w.val ∈ ancQ then [] else [w.val] := by
  decide +kernel

theorem hs0_length : hs0.length = 108 := by decide +kernel

theorem rel_init (β : BitAssignment 108) (hv : D.Horner.valid β) : Rel HT β hs0 β := by
  refine ⟨hs0_length, fun w ↦ ?_⟩
  rw [gs_hs0]
  split_ifs with h
  · have := hv w.val h
    rw [wq_eq' w.val w.isLt] at this
    rw [this]; rfl
  · rw [fev_single]

/-- The `okL` check does not depend on the record data when there is no deferred HMR. -/
theorem okL_noHm {n : ℕ} (R R' : ℕ → BitAssignment n → ZMod 2) (C C' : ℕ → ZMod 2) :
    ∀ (l : List (Pc n)) (β : BitAssignment n), NoHm l → okL R C l β → okL R' C' l β
  | [], _, _, _ => trivial
  | p :: ps, β, hN, h => by
    refine ⟨?_, okL_noHm R R' C C' ps _ (fun q hq ↦ hN q (List.mem_cons_of_mem _ hq)) h.2⟩
    have hp := hN p List.mem_cons_self
    have h1 := h.1
    cases p with
    | hmr v a => exact absurd rfl (hp v a)
    | _ => exact h1

theorem run_valid (β : BitAssignment 108) (hv : D.Horner.valid β) :
    okL (fun _ _ ↦ 0) (fun _ ↦ 0) (hornerCodes.map toPc) β ∧
      Rel HT β hs1971 (runL (hornerCodes.map toPc) β) := by
  have h := runC_sound HT β (fun v _ ↦ fev HT β [recW v]) (fun _ _ _ _ _ ↦ rfl) hornerCodes 109 179
    hs0 hs1971 β run_codes (rel_init β hv)
  exact ⟨okL_noHm _ _ _ _ _ _ (noHm_codes _ codes_notHm) h.1, h.2⟩

/-! ## Final state -/

theorem fin_lo : ∀ j : Fin 12, gs hs1971 (loQ.getD j 0) = fs3.getD j [] := by decide +kernel

theorem fin_hi : ∀ j : Fin 6, gs hs1971 (hiQ.getD j 0) = tog 108 (hd.getD j []) := by decide +kernel

theorem fin_other : ∀ w : Fin 108, w.val ∉ loQ → w.val ∉ hiQ →
    gs hs1971 w.val = if w.val ∈ ancQ then [] else [w.val] := by decide +kernel

/-! ## Certificates → arithmetic -/

theorem chk_sound (m : ℕ) (ss : List St) (b t : Bag) (h : chk m ss b t = true)
    (β : BitAssignment 108) : Vb HT β t % 2 ^ m = Vb HT β b % 2 ^ m := by
  unfold chk at h
  split at h
  · rename_i b' hb
    rw [← Vb_perm HT β (List.isPerm_iff.mp h), runB_sound HT m β ss b b' hb]
  · simp at h

/-- Value of 12 forms as a little-endian number. -/
def Lv (β : BitAssignment 108) (fs : List (List ℕ)) : ℕ :=
  ∑ i : Fin 12, (fev HT β (fs.getD i [])).val * 2 ^ (i : ℕ)

/-- Value of 6 forms as a little-endian number. -/
def Hv (β : BitAssignment 108) (fs : List (List ℕ)) : ℕ :=
  ∑ i : Fin 6, (fev HT β (fs.getD i [])).val * 2 ^ (i : ℕ)

theorem Vb_loBag (β : BitAssignment 108) (fs : List (List ℕ)) :
    Vb HT β (loBag fs) = 2 * Lv β fs := by
  simp only [Vb, loBag, Lv, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp
  ring

theorem Vb_hiBag (β : BitAssignment 108) (fs : List (List ℕ)) : Vb HT β (hiBag fs) = Hv β fs := by
  simp only [Vb, hiBag, Hv, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp
  ring

theorem fev_foldr_tog (β : BitAssignment 108) (init : List ℕ) :
    ∀ qs : List ℕ, fev HT β (qs.foldr tog init) = (qs.map (av HT β)).sum + fev HT β init
  | [] => by simp
  | q :: qs => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [fev_tog, fev_foldr_tog β init qs]; ring

theorem fev_atomForm (β : BitAssignment 108) (f : List ℕ × Bool) (hf : ∀ q ∈ f.1, q < 108) :
    fev HT β (atomForm f) = formBit β f := by
  unfold atomForm formBit
  rw [fev_foldr_tog]
  have e1 : f.1.map (av HT β) = f.1.map fun q ↦ β (wq q) :=
    List.map_congr_left fun q hq ↦ by rw [av_inp β q (hf q hq), wq_eq' q (hf q hq)]
  have e2 : fev HT β (if f.2 = true then [108] else []) = if f.2 = true then 1 else 0 := by
    split_ifs
    · simp [fev, av_one]
    · rfl
  rw [e1, e2]

/-- Column part of `passAdd`. -/
def Cs (β : BitAssignment 108) (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) : ℕ :=
  (p.1.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum).sum

/-- Guard part of `passAdd`. -/
def Gs (β : BitAssignment 108) (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) : ℕ :=
  (p.2.map fun f ↦ (formBit β f).val).sum

theorem passAdd_eq (β : BitAssignment 108)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) :
    passAdd β p = Cs β p + Gs β p / 2 := rfl

theorem Vb_col1 (β : BitAssignment 108) (e : ℕ) :
    ∀ fs : List (List ℕ × Bool), (∀ f ∈ fs, ∀ q ∈ f.1, q < 108) →
      Vb HT β (fs.map fun f ↦ (e + 1, atomForm f)) = 2 * (2 ^ e * (fs.map fun f ↦ (formBit β f).val).sum)
  | [], _ => rfl
  | f :: fs, h => by
    rw [List.map_cons, Vb_cons, Vb_col1 β e fs (fun g hg ↦ h g (List.mem_cons_of_mem _ hg)),
      fev_atomForm β f (h f List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons, pow_succ]
    ring

theorem Vb_cols (β : BitAssignment 108) :
    ∀ cs : List (ℕ × List (List ℕ × Bool)), (∀ c ∈ cs, ∀ f ∈ c.2, ∀ q ∈ f.1, q < 108) →
      Vb HT β (cs.flatMap fun c ↦ c.2.map fun f ↦ (c.1 + 1, atomForm f)) =
        2 * (cs.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum).sum
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatMap_cons, Vb_append, Vb_col1 β c.1 c.2 (h c List.mem_cons_self),
      Vb_cols β cs (fun d hd ↦ h d (List.mem_cons_of_mem _ hd))]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem Vb_guard (β : BitAssignment 108) :
    ∀ fs : List (List ℕ × Bool), (∀ f ∈ fs, ∀ q ∈ f.1, q < 108) →
      Vb HT β (fs.map fun f ↦ (0, atomForm f)) = (fs.map fun f ↦ (formBit β f).val).sum
  | [], _ => rfl
  | f :: fs, h => by
    rw [List.map_cons, Vb_cons, Vb_guard β fs (fun g hg ↦ h g (List.mem_cons_of_mem _ hg)),
      fev_atomForm β f (h f List.mem_cons_self)]
    simp

/-- All form qubits are wires. -/
def formsLt : Bool :=
  passes.all fun p ↦ (p.1.all fun c ↦ c.2.all fun f ↦ f.1.all fun q ↦ decide (q < 108)) &&
    (p.2.all fun f ↦ f.1.all fun q ↦ decide (q < 108))

theorem formsLt_true : formsLt = true := by decide +kernel

theorem forms_lt (k : ℕ) (hk : k < 3) :
    (∀ c ∈ (passes.getD k ([], [])).1, ∀ f ∈ c.2, ∀ q ∈ f.1, q < 108) ∧
      (∀ f ∈ (passes.getD k ([], [])).2, ∀ q ∈ f.1, q < 108) := by
  have h := formsLt_true
  unfold formsLt at h
  have hm : passes.getD k ([], []) ∈ passes := by
    have hl : k < passes.length := by
      have : passes.length = 3 := rfl
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem _
  have hp := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  exact ⟨fun c hc f hf q hq ↦ hp.1 c hc f hf q hq, fun f hf q hq ↦ hp.2 f hf q hq⟩

theorem Vb_colBag (β : BitAssignment 108) (k : ℕ) (hk : k < 3) :
    Vb HT β (colBag (passes.getD k ([], []))) = 2 * Cs β (passes.getD k ([], [])) :=
  Vb_cols β _ (forms_lt k hk).1

theorem Vb_guardBag (β : BitAssignment 108) (k : ℕ) (hk : k < 3) :
    Vb HT β (guardBag (passes.getD k ([], []))) = Gs β (passes.getD k ([], [])) :=
  Vb_guard β _ (forms_lt k hk).2

theorem Lv_lt (β : BitAssignment 108) (fs : List (List ℕ)) : Lv β fs < 4096 :=
  sum_lt 12 (fun i ↦ fev HT β (fs.getD i []))

theorem Hv_lt (β : BitAssignment 108) (fs : List (List ℕ)) : Hv β fs < 64 :=
  sum_lt 6 (fun i ↦ fev HT β (fs.getD i []))

theorem pass_arith (a L L' C G : ℕ) (ha : a ≤ 1) (hL' : L' < 4096)
    (h : (a + 2 * L') % 2 ^ 13 = (2 * L + 2 * C + G) % 2 ^ 13) : L' = (L + (C + G / 2)) % 2 ^ 12 := by
  norm_num at h ⊢
  omega

theorem lv_pass1 (β : BitAssignment 108) :
    Lv β fs1 = (Lv β fs0 + passAdd β (passes.getD 0 ([], []))) % 2 ^ 12 := by
  have h := chk_sound _ _ _ _ cert1 β
  rw [Vb_append, Vb_append, Vb_append, Vb_loBag, Vb_loBag, Vb_colBag β 0 (by norm_num),
    Vb_guardBag β 0 (by norm_num)] at h
  rw [passAdd_eq]
  have key : ∀ f, Vb HT β [(0, f)] ≤ 1 := by
    intro f
    rw [Vb_cons, Vb_nil, _root_.pow_zero, one_mul, add_zero]
    exact Nat.le_of_lt_succ (ZMod.val_lt _)
  exact pass_arith (Vb HT β gs1) _ _ _ _ (key _) (Lv_lt β fs1) (by rw [← h]; try ring_nf)

theorem lv_pass2 (β : BitAssignment 108) :
    Lv β fs2 = (Lv β fs1 + passAdd β (passes.getD 1 ([], []))) % 2 ^ 12 := by
  have h := chk_sound _ _ _ _ cert2 β
  rw [Vb_append, Vb_append, Vb_append, Vb_loBag, Vb_loBag, Vb_colBag β 1 (by norm_num),
    Vb_guardBag β 1 (by norm_num)] at h
  rw [passAdd_eq]
  rw [show Vb HT β gs2 = 0 from rfl] at h
  exact pass_arith 0 _ _ _ _ (by norm_num) (Lv_lt β fs2) (by rw [← h]; try ring_nf)

theorem lv_pass3 (β : BitAssignment 108) :
    Lv β fs3 = (Lv β fs2 + passAdd β (passes.getD 2 ([], []))) % 2 ^ 12 := by
  have h := chk_sound _ _ _ _ cert3 β
  rw [Vb_append, Vb_append, Vb_append, Vb_loBag, Vb_loBag, Vb_colBag β 2 (by norm_num),
    Vb_guardBag β 2 (by norm_num)] at h
  rw [passAdd_eq]
  rw [show Vb HT β gs3 = 0 from rfl] at h
  exact pass_arith 0 _ _ _ _ (by norm_num) (Lv_lt β fs3) (by rw [← h]; try ring_nf)

/-! ## Semantics of the passes -/

theorem fs0_get : ∀ i : Fin 12, fs0.getD i [] = [loQ.getD i 0] := by decide +kernel
theorem loQ_lt : ∀ i : Fin 12, loQ.getD i 0 < 108 := by decide +kernel
theorem hiQ_lt : ∀ i : Fin 6, hiQ.getD i 0 < 108 := by decide +kernel

theorem loW_eq (i : Fin 12) : loW i = ⟨loQ.getD i 0, loQ_lt i⟩ := wq_eq' _ _
theorem hiW_eq (i : Fin 6) : hiW i = ⟨hiQ.getD i 0, hiQ_lt i⟩ := wq_eq' _ _

theorem Lv_fs0 (β : BitAssignment 108) : Lv β fs0 = regVal loW β := by
  unfold Lv regVal
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fs0_get i, loW_eq i]
  exact congrArg (fun x : ZMod 2 ↦ x.val * 2 ^ (i : ℕ)) (fev_single β ⟨loQ.getD i 0, loQ_lt i⟩)

/-- The `i`-th pass. -/
abbrev P (k : ℕ) : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool) := passes.getD k ([], [])

theorem passes_eq : passes = [P 0, P 1, P 2] := rfl

theorem passStep_off (γ : BitAssignment 108) (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool))
    (w : Wire 108) (hw : ∀ i, loW i ≠ w) : passStep γ p w = γ w :=
  regWrite_off loW _ γ w hw

theorem passAdd_off (γ γ' : BitAssignment 108) (hoff : ∀ w, (∀ i, loW i ≠ w) → γ w = γ' w)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) (hp : p ∈ passes) :
    passAdd γ p = passAdd γ' p := by
  have hall := LP1EProof.HornerI.formsOff_true
  unfold LP1EProof.HornerI.formsOff at hall
  have hp' := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp'
  refine LP1EProof.HornerI.passAdd_congr γ γ' p fun f hf q hq ↦ hoff _ fun i ↦ ?_
  rcases hf with ⟨c, hc, hfc⟩ | hf
  · exact hp'.1 c hc f hfc q hq i (List.mem_finRange i)
  · exact hp'.2 f hf q hq i (List.mem_finRange i)

theorem regVal_passStep (γ : BitAssignment 108)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) :
    regVal loW (passStep γ p) = (regVal loW γ + passAdd γ p) % 2 ^ 12 :=
  by unfold passStep; rw [regVal_regWrite loW LP1EProof.HornerI.loW_inj, Nat.mod_mod]

theorem mem_P (k : ℕ) (hk : k < 3) : P k ∈ passes := by
  have hl : k < passes.length := by
    have : passes.length = 3 := rfl
    omega
  simp only [P, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem _

/-- After the three passes. -/
def γ3 (β : BitAssignment 108) : BitAssignment 108 :=
  passStep (passStep (passStep β (P 0)) (P 1)) (P 2)

theorem foldl_eq (β : BitAssignment 108) : passes.foldl passStep β = γ3 β := by
  rw [passes_eq]; rfl

theorem γ3_off (β : BitAssignment 108) (w : Wire 108) (hw : ∀ i, loW i ≠ w) : γ3 β w = β w := by
  unfold γ3; rw [passStep_off _ _ w hw, passStep_off _ _ w hw, passStep_off _ _ w hw]

theorem regVal_γ3 (β : BitAssignment 108) : regVal loW (γ3 β) = Lv β fs3 := by
  have o1 : ∀ w, (∀ i, loW i ≠ w) → passStep β (P 0) w = β w := fun w hw ↦ passStep_off _ _ w hw
  have o2 : ∀ w, (∀ i, loW i ≠ w) → passStep (passStep β (P 0)) (P 1) w = β w :=
    fun w hw ↦ by rw [passStep_off _ _ w hw, passStep_off _ _ w hw]
  unfold γ3
  rw [regVal_passStep, regVal_passStep, regVal_passStep, lv_pass3, lv_pass2, lv_pass1, Lv_fs0,
    passAdd_off _ β o1 _ (mem_P 1 (by norm_num)), passAdd_off _ β o2 _ (mem_P 2 (by norm_num))]

theorem γ3_lo (β : BitAssignment 108) (j : Fin 12) :
    γ3 β (loW j) = fev HT β (fs3.getD j []) := by
  have h0 : γ3 β (loW j) = if ((regVal loW (passStep (passStep β (P 0)) (P 1)) +
      passAdd (passStep (passStep β (P 0)) (P 1)) (P 2)) % 2 ^ 12).testBit j then 1 else 0 := by
    unfold γ3 passStep
    exact regWrite_on loW LP1EProof.HornerI.loW_inj _ _ j
  have h1 : regVal loW (γ3 β) = (regVal loW (passStep (passStep β (P 0)) (P 1)) +
      passAdd (passStep (passStep β (P 0)) (P 1)) (P 2)) % 2 ^ 12 := regVal_passStep _ _
  rw [h0, ← h1, regVal_γ3]
  unfold Lv
  rw [sum_testBit, dif_pos j.isLt]
  exact ite_decide_eq _

/-! ## The decrement -/

theorem compl6 (x : Fin 6 → ZMod 2) :
    (∑ i : Fin 6, (x i + 1).val * 2 ^ (i : ℕ)) + (∑ i : Fin 6, (x i).val * 2 ^ (i : ℕ)) = 63 := by
  have c : ∀ y : ZMod 2, (y + 1).val + y.val = 1 := by decide
  have c0 := c (x 0); have c1 := c (x 1); have c2 := c (x 2)
  have c3 := c (x 3); have c4 := c (x 4); have c5 := c (x 5)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
  norm_num
  omega

theorem fev_tog108 (β : BitAssignment 108) (f : List ℕ) : fev HT β (tog 108 f) = fev HT β f + 1 := by
  rw [fev_tog, av_one, add_comm]

theorem Hv_comp (β : BitAssignment 108) :
    Hv β (hiQ.map fun q ↦ tog 108 [q]) + regVal hiW β = 63 := by
  have e : ∀ i : Fin 6, fev HT β ((hiQ.map fun q ↦ tog 108 [q]).getD i []) = β (hiW i) + 1 := by
    intro i
    have : (hiQ.map fun q ↦ tog 108 [q]).getD i [] = tog 108 [hiQ.getD i 0] := by
      revert i; decide +kernel
    rw [this, fev_tog108, hiW_eq i, fev_nat β _ (hiQ_lt i)]
  unfold Hv regVal
  simp only [e]
  exact compl6 (fun i ↦ β (hiW i))

theorem hi_off_lo : ∀ i j, loW i ≠ hiW j := by decide +kernel

theorem dec_bits (β : BitAssignment 108) (j : Fin 6) :
    (if ((regVal hiW (γ3 β) + 2 ^ 6 - (γ3 β (loW 11)).val) % 2 ^ 6).testBit j then (1 : ZMod 2)
      else 0) = fev HT β (tog 108 (hd.getD j [])) := by
  have hreg : regVal hiW (γ3 β) = regVal hiW β := by
    unfold regVal
    exact Finset.sum_congr rfl fun i _ ↦ by rw [γ3_off β _ (fun k ↦ hi_off_lo k i)]
  have hb : γ3 β (loW 11) = fev HT β (fs3.getD 11 []) := γ3_lo β 11
  have hc := chk_sound _ _ _ _ cert4 β
  rw [Vb_cons, Vb_hiBag, Vb_hiBag, _root_.pow_zero, one_mul] at hc
  have hcomp := Hv_comp β
  have hHv := Hv_lt β hd
  have hbl : (fev HT β (fs3.getD 11 [])).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  have hN := compl6 (fun i ↦ fev HT β (hd.getD i []))
  have key : (regVal hiW (γ3 β) + 2 ^ 6 - (γ3 β (loW 11)).val) % 2 ^ 6 =
      ∑ i : Fin 6, (fev HT β (hd.getD i []) + 1).val * 2 ^ (i : ℕ) := by
    rw [hreg, hb]
    have hN' : (∑ i : Fin 6, (fev HT β (hd.getD i []) + 1).val * 2 ^ (i : ℕ)) + Hv β hd = 63 := hN
    generalize (∑ i : Fin 6, (fev HT β (hd.getD i []) + 1).val * 2 ^ (i : ℕ)) = S at hN' ⊢
    generalize Hv β hd = D at hN' hHv hc
    generalize Hv β (hiQ.map fun q ↦ tog 108 [q]) = Cm at hc hcomp
    generalize regVal hiW β = h at hcomp ⊢
    generalize (fev HT β (fs3.getD 11 [])).val = b at hbl hc ⊢
    norm_num at hc ⊢
    omega
  rw [key, sum_testBit, dif_pos j.isLt, fev_tog108]
  exact ite_decide_eq _

/-! ## E5 -/

theorem wire_cases : ∀ w : Fin 108, (∃ j, loW j = w) ∨ (∃ j, hiW j = w) ∨
    (w.val ∉ loQ ∧ w.val ∉ hiQ) := by decide +kernel

theorem off_lo : ∀ w : Fin 108, w.val ∉ loQ → ∀ i, loW i ≠ w := by decide +kernel
theorem off_hi : ∀ w : Fin 108, w.val ∉ hiQ → ∀ i, hiW i ≠ w := by decide +kernel

theorem run_eq_g (β : BitAssignment 108) (hv : D.Horner.valid β) :
    runL (hornerCodes.map toPc) β = D.Horner.g β := by
  obtain ⟨-, hrel⟩ := run_valid β hv
  funext w
  rw [hrel.2 w]
  have hg : D.Horner.g β = regWrite hiW ((regVal hiW (γ3 β) + 2 ^ 6 - (γ3 β (loW 11)).val) % 2 ^ 6)
      (γ3 β) := by
    unfold D.Horner.g; rw [foldl_eq]
  rw [hg]
  rcases wire_cases w with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨h1, h2⟩
  · rw [regWrite_off hiW _ _ _ (fun i ↦ (hi_off_lo j i).symm), γ3_lo, loW_eq j, fin_lo]
  · rw [regWrite_on hiW LP1EProof.HornerI.hiW_inj, dec_bits, hiW_eq j, fin_hi]
  · rw [regWrite_off hiW _ _ _ (off_hi w h2), γ3_off β w (off_lo w h1), fin_other w h1 h2]
    split_ifs with ha
    · have := hv w.val ha
      rw [wq_eq' w.val w.isLt] at this
      rw [this]; rfl
    · exact fev_single β w

theorem block_realizes' :
    RealizesCleanOn D.Horner.program D.Horner.valid D.Horner.g D.Horner.wr :=
  clean_of_codes hornerCodes codes_notHm _ (wp_of_translate translate_eq) _ _
    fun β hβ ↦ ⟨(run_valid β hβ).1, run_eq_g β hβ⟩

end LP1EProof.HornerP
