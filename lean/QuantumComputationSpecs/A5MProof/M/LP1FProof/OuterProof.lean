/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of F1 (`horner_outer_fwd` clean realization) for the copied definitions `LP1FProof.D`. Method:
(a) `OuterSyn.translate_eq` (`rfl`); (b) the hash-consed checked symbolic run
`OuterRunAll.run_codes` (`HCSim.runC2_sound`) gives the `okL` check and every output wire as an
affine form over the atom table `OT`; (c) the column certificate `OuterCertChk.cert0..13` (generic checker `LP1EProof.Cert.runB_sound`, reused unchanged) gives `2·T + S + K ≡ 2·T' + r₀ (mod
2^29)`; (d) arithmetic (`omega`) and bitwise matching with `D.g`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.LP1FProof.OuterCertChk

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace LP1FProof.OuterP

open LP1Spec LP1Proof LP1Proof.B1 LP1ESpec LP1EProof LP1EProof.Cert LP1EProof.RegW LP1FProof.HC
  LP1FSpec.Outer

/-! ## Table and states -/

theorem OT_inp : ∀ w < 108, OT[w]? = some (.inp w) := by decide +kernel

theorem OT_one : OT[108]? = some .one := by decide +kernel

theorem av_inp (β : BitAssignment 108) (w : ℕ) (hw : w < 108) : av OT β w = β ⟨w, hw⟩ := by
  rw [av_spec OT β w _ (OT_inp w hw) (by simp [AD.idx])]
  simp [dv, hw]

theorem av_one (β : BitAssignment 108) : av OT β 108 = 1 := by
  rw [av_spec OT β 108 _ OT_one (by simp [AD.idx])]
  rfl

theorem fev_single (β : BitAssignment 108) (w : Fin 108) : fev OT β [w.val] = β w := by
  simp [fev, av_inp β w.val w.isLt]

theorem wq_eq' (k : ℕ) (h : k < 108) : wq k = ⟨k, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

theorem gs_os0 : ∀ w : Fin 108, gs os0 w.val = if w.val ∈ ancQ then [] else [w.val] := by
  decide +kernel

theorem os0_length : os0.length = 108 := by decide +kernel

theorem rel_init (β : BitAssignment 108) (hv : D.valid β) : Rel OT β os0 β := by
  refine ⟨os0_length, fun w ↦ ?_⟩
  rw [gs_os0]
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

theorem run_valid (β : BitAssignment 108) (hv : D.valid β) :
    okL (fun _ _ ↦ 0) (fun _ ↦ 0) (outerCodes.map toPc) β ∧
      Rel OT β os20 (runL (outerCodes.map toPc) β) := by
  have h := runC2_sound OT β (fun v _ ↦ fev OT β [recW v]) (fun _ _ _ _ _ ↦ rfl) outerCodes 109 379
    os0 os20 β run_codes (rel_init β hv)
  exact ⟨okL_noHm _ _ _ _ _ _ (noHm_codes _ codes_notHm) h.1, h.2⟩

/-! ## Final state -/

theorem fin_t : ∀ j : Fin 28, gs os20 (tgtQ.getD j 0) = fsF.getD j [] := by decide +kernel

theorem fin_other : ∀ w : Fin 108, w.val ∉ tgtQ →
    gs os20 w.val = if w.val ∈ ancQ then [] else [w.val] := by decide +kernel

/-! ## Certificate → value identity -/

theorem ochk_sound (m : ℕ) (ss : List St) (b b' : Bag) (h : ochk m ss b b' = true)
    (β : BitAssignment 108) : Vb OT β b' % 2 ^ m = Vb OT β b % 2 ^ m := by
  unfold ochk at h
  split at h
  · rename_i b'' hb
    have e : b'' = b' := by simpa using h
    rw [← e, runB_sound OT m β ss b b'' hb]
  · simp at h

theorem final_perm' (β : BitAssignment 108) : Vb OT β ob14 = Vb OT β (tBag fsF ++ [(0, r0)]) :=
  Vb_perm OT β (List.isPerm_iff.mp final_perm)

theorem cert_all (β : BitAssignment 108) :
    Vb OT β (tBag fsF ++ [(0, r0)]) % 2 ^ 29 = Vb OT β ob0 % 2 ^ 29 := by
  rw [← final_perm' β, ochk_sound _ _ _ _ cert13, ochk_sound _ _ _ _ cert12, ochk_sound _ _ _ _ cert11,
    ochk_sound _ _ _ _ cert10, ochk_sound _ _ _ _ cert9, ochk_sound _ _ _ _ cert8,
    ochk_sound _ _ _ _ cert7, ochk_sound _ _ _ _ cert6, ochk_sound _ _ _ _ cert5,
    ochk_sound _ _ _ _ cert4, ochk_sound _ _ _ _ cert3, ochk_sound _ _ _ _ cert2,
    ochk_sound _ _ _ _ cert1, ochk_sound _ _ _ _ cert0]

/-- Value of 28 forms as a little-endian number. -/
def Tv (β : BitAssignment 108) (fs : List (List ℕ)) : ℕ :=
  ∑ i : Fin 28, (fev OT β (fs.getD i [])).val * 2 ^ (i : ℕ)

theorem Vb_rangeN (β : BitAssignment 108) (fs : List (List ℕ)) : ∀ n : ℕ,
    Vb OT β ((List.range n).map fun j ↦ (j + 1, fs.getD j [])) =
      2 * ∑ i : Fin n, (fev OT β (fs.getD i [])).val * 2 ^ (i : ℕ)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, Vb_append, Vb_rangeN β fs n, Fin.sum_univ_castSucc]
    simp only [List.map_cons, List.map_nil, Vb_cons, Vb_nil, Fin.coe_castSucc, Fin.val_last]
    rw [pow_succ]; ring

theorem Vb_tBag (β : BitAssignment 108) (fs : List (List ℕ)) : Vb OT β (tBag fs) = 2 * Tv β fs :=
  Vb_rangeN β fs 28

theorem fev_foldr_tog (β : BitAssignment 108) (init : List ℕ) :
    ∀ qs : List ℕ, fev OT β (qs.foldr tog init) = (qs.map (av OT β)).sum + fev OT β init
  | [] => by simp
  | q :: qs => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [fev_tog, fev_foldr_tog β init qs]; ring

theorem fev_atomForm (β : BitAssignment 108) (f : List ℕ × Bool) (hf : ∀ q ∈ f.1, q < 108) :
    fev OT β (atomForm f) = formBit β f := by
  unfold atomForm formBit
  rw [fev_foldr_tog]
  have e1 : f.1.map (av OT β) = f.1.map fun q ↦ β (wq q) :=
    List.map_congr_left fun q hq ↦ by rw [av_inp β q (hf q hq), wq_eq' q (hf q hq)]
  have e2 : fev OT β (if f.2 = true then [108] else []) = if f.2 = true then 1 else 0 := by
    split_ifs
    · simp [fev, av_one]
    · rfl
  rw [e1, e2]

theorem Vb_forms (β : BitAssignment 108) (e : ℕ) : ∀ fs : List (List ℕ × Bool),
    (∀ f ∈ fs, ∀ q ∈ f.1, q < 108) →
    Vb OT β (fs.map fun f ↦ (e, atomForm f)) = 2 ^ e * (fs.map fun f ↦ (formBit β f).val).sum
  | [], _ => by simp [Vb]
  | f :: fs, h => by
    rw [List.map_cons, Vb_cons, Vb_forms β e fs (fun f' hf' ↦ h f' (List.mem_cons_of_mem _ hf')),
      List.map_cons, List.sum_cons, fev_atomForm β f (h f List.mem_cons_self)]
    ring

theorem Vb_cols (β : BitAssignment 108) : ∀ cs : List (ℕ × List (List ℕ × Bool)),
    (∀ c ∈ cs, ∀ f ∈ c.2, ∀ q ∈ f.1, q < 108) →
    Vb OT β (cs.flatMap fun c ↦ c.2.map fun f ↦ (c.1, atomForm f)) =
      (cs.map fun c ↦ 2 ^ c.1 * (c.2.map fun f ↦ (formBit β f).val).sum).sum
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatMap_cons, Vb_append, Vb_cols β cs (fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')),
      List.map_cons, List.sum_cons, Vb_forms β c.1 c.2 (h c List.mem_cons_self)]

def colsLt : Bool := cols.all fun c ↦ c.2.all fun f ↦ f.1.all fun q ↦ decide (q < 108)

theorem colsLt_true : colsLt = true := by decide +kernel

theorem Vb_colBag (β : BitAssignment 108) : Vb OT β colBag = D.colSum β := by
  unfold colBag D.colSum
  refine Vb_cols β cols fun c hc f hf q hq ↦ ?_
  have h := colsLt_true
  unfold colsLt at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h c hc f hf q hq

theorem Vb_kBag (β : BitAssignment 108) : Vb OT β kBag = constK := by
  have e : fev OT β [108] = 1 := by simp [fev, av_one]
  simp only [kBag, Vb, List.map_cons, List.map_nil, e, List.sum_cons, List.sum_nil]
  simp [ZMod.val_one, constK]

theorem tgtQ_lt : ∀ i : Fin 28, tgtQ.getD i 0 < 108 := by decide +kernel

theorem fs0_get : ∀ i : Fin 28, fs0.getD i [] = [tgtQ.getD i 0] := by decide +kernel

theorem tW_eq (i : Fin 28) : D.tW i = ⟨tgtQ.getD i 0, tgtQ_lt i⟩ := wq_eq' _ _

theorem Tv_fs0 (β : BitAssignment 108) : Tv β fs0 = regVal D.tW β := by
  unfold Tv regVal
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fs0_get i, tW_eq i, fev_single β ⟨_, tgtQ_lt i⟩]

theorem Tv_lt (β : BitAssignment 108) (fs : List (List ℕ)) : Tv β fs < 2 ^ 28 :=
  sum_lt 28 (fun i ↦ fev OT β (fs.getD i []))

theorem arith (A B C r : ℕ) (hA : A < 2 ^ 28) (hr : r ≤ 1)
    (h : (2 * A + r) % 2 ^ 29 = (2 * B + C) % 2 ^ 29) : A = (B + C / 2) % 2 ^ 28 := by
  norm_num at h ⊢
  omega

theorem value (β : BitAssignment 108) : Tv β fsF = (regVal D.tW β + D.addend β) % 2 ^ 28 := by
  have h := cert_all β
  have e0 : Vb OT β ob0 = 2 * regVal D.tW β + (D.colSum β + constK) := by
    unfold ob0
    rw [Vb_append, Vb_append, Vb_tBag, Tv_fs0, Vb_colBag, Vb_kBag]; ring
  rw [e0, Vb_append, Vb_tBag, Vb_cons, Vb_nil, _root_.pow_zero, one_mul, add_zero] at h
  have hr : (fev OT β r0).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  exact arith _ _ _ _ (Tv_lt β fsF) hr h

/-! ## F1 -/

theorem wire_cases : ∀ w : Fin 108, (∃ j, D.tW j = w) ∨ w.val ∉ tgtQ := by decide +kernel

theorem off_t : ∀ w : Fin 108, w.val ∉ tgtQ → ∀ i, D.tW i ≠ w := by decide +kernel

theorem run_eq_g (β : BitAssignment 108) (hv : D.valid β) :
    runL (outerCodes.map toPc) β = D.g β := by
  obtain ⟨-, hrel⟩ := run_valid β hv
  funext w
  rw [hrel.2 w]
  unfold D.g
  rcases wire_cases w with ⟨j, rfl⟩ | h1
  · rw [regWrite_on D.tW OuterI.tW_inj, ← value β, tW_eq j, fin_t]
    unfold Tv
    rw [sum_testBit, dif_pos j.isLt]
    exact (ite_decide_eq _).symm
  · rw [regWrite_off D.tW _ _ _ (off_t w h1), fin_other w h1]
    split_ifs with ha
    · have := hv w.val ha
      rw [wq_eq' w.val w.isLt] at this
      rw [this]; rfl
    · exact fev_single β w

theorem block_realizes' : RealizesCleanOn D.program D.valid D.g D.wr :=
  clean_of_codes outerCodes codes_notHm _ (wp_of_translate translate_eq) _ _
    fun β hβ ↦ ⟨(run_valid β hβ).1, run_eq_g β hβ⟩

end LP1FProof.OuterP
