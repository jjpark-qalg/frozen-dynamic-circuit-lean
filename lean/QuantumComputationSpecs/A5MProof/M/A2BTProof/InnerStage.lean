/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

`horner_inner_fwd` computes the model's `loReg` / `hiReg`.

* `inner_run` — `brun hornerInnerFwd β = LP1EProof.D.Horner.g β` when the 22 carries are 0 (the
  L-P1E theorems `run_valid`, `run_eq_g`, moved to the instruction list by `cd_run`);
* `inner_g` — the data function in numbers: `lo ← (lo + Σ passAdd) mod 2^12`, `hi ← (hi + 2^6 -
  lo'[11]) mod 2^6`, the other wires unchanged;
* `inner_model` — if before the block the `lo` / `hi` registers hold `wLo w` / `wHi w`, the C2 wires
  hold `wC2 w` and wires 7–16 hold `zi`, then after it the 17 accumulator wires hold `acc1Reg w zi`
  (`aWire`). Uses `InnerId.passAdd_sdRows`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.InnerId
public import QuantumComputationSpecs.A5MProof.M.A2BTProof.AddTools
public import QuantumComputationSpecs.A5MProof.M.LP1EProof.HornerProof
public import QuantumComputationSpecs.A5MProof.M.LP1EProof.HornerInj
public import QuantumComputationSpecs.A5MSpec.M.G5P1Spec.Data.HornerInnerFwd
public import QuantumComputationSpecs.A5MSpec.M.G4BrSpec.Reg

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open Operator LP1Spec G5P1Spec G5P1Proof
open LP1Proof (Pc runL okL)
open LP1Proof.B1 (Cd toPc)
open LP1EProof.RegW (regVal_regWrite regWrite_off regVal_lt)
open LP1EProof.D.Horner (loW hiW passAdd passStep)
open LP1ESpec.Horner (passes)
open LP1EProof.HornerP (hornerCodes)
open LP1EProof.HornerI (loW_inj hiW_inj formsOff formsOff_true passAdd_congr)
open LP2Spec.M40 (sdRows)
open G4BrSpec (wLo wHi wC2 loReg loNeg hiReg acc1Reg mconstNeg)

set_option maxRecDepth 1000000 in
theorem inner_data : G5P1Spec.Data.hornerInnerFwd = hornerCodes.flatMap cdG := by decide +kernel

set_option maxRecDepth 1000000 in
theorem inner_wf : hornerCodes.all wfCd = true := by decide +kernel

/-- **the classical run of `horner_inner_fwd` is the data function `g`** when the carries
are 0 -/
theorem inner_run (β : BitAssignment 108) (hv : LP1EProof.D.Horner.valid β) :
    brun G5P1Spec.Data.hornerInnerFwd β = LP1EProof.D.Horner.g β := by
  rw [inner_data, cd_run _ _ hornerCodes inner_wf β (LP1EProof.HornerP.run_valid β hv).1]
  exact LP1EProof.HornerP.run_eq_g β hv

/-- the forms of the passes do not read `lo` -/
theorem passAdd_off (β β' : BitAssignment 108) (hoff : ∀ w, (∀ i, loW i ≠ w) → β w = β' w)
    (p : List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)) (hp : p ∈ passes) :
    passAdd β p = passAdd β' p := by
  have hall := formsOff_true
  unfold formsOff at hall
  have hp' := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp'
  refine passAdd_congr β β' p fun f hf q hq ↦ hoff _ fun i ↦ ?_
  rcases hf with ⟨c, hc, hfc⟩ | hf
  · exact hp'.1 c hc f hfc q hq i (List.mem_finRange i)
  · exact hp'.2 f hf q hq i (List.mem_finRange i)

theorem fold_lo : ∀ (ps : List (List (ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool)))
    (β : BitAssignment 108), (∀ p ∈ ps, p ∈ passes) →
    regVal loW (ps.foldl passStep β) = (regVal loW β + (ps.map (passAdd β)).sum) % 2 ^ 12 ∧
      ∀ w, (∀ i, loW i ≠ w) → (ps.foldl passStep β) w = β w
  | [], β, _ => by
      refine ⟨?_, fun _ _ ↦ rfl⟩
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (regVal_lt loW β)).symm
  | p :: ps, β, h => by
      have hoff1 : ∀ w, (∀ i, loW i ≠ w) → passStep β p w = β w := fun w hw ↦ by
        unfold passStep
        exact regWrite_off loW _ _ _ hw
      have hv1 : regVal loW (passStep β p) = (regVal loW β + passAdd β p) % 2 ^ 12 := by
        unfold passStep
        rw [regVal_regWrite loW loW_inj, Nat.mod_mod]
      obtain ⟨ih1, ih2⟩ := fold_lo ps (passStep β p) (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
      have hsum : (ps.map (passAdd (passStep β p))) = ps.map (passAdd β) :=
        List.map_congr_left fun q hq ↦
          passAdd_off _ _ hoff1 q (h q (List.mem_cons_of_mem _ hq))
      refine ⟨?_, fun w hw ↦ (ih2 w hw).trans (hoff1 w hw)⟩
      rw [List.foldl_cons, ih1, hv1, hsum, List.map_cons, List.sum_cons]
      omega

theorem regVal_congr {k : ℕ} (ws : Fin k → Wire 108) (β γ : BitAssignment 108)
    (h : ∀ i, β (ws i) = γ (ws i)) : regVal ws β = regVal ws γ := by
  unfold regVal
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

theorem lo_hi_off : ∀ (i : Fin 12) (j : Fin 6), loW i ≠ hiW j := by decide

/-- bit 11 of the `lo` register -/
theorem lo_bit11 (γ : BitAssignment 108) : (γ (loW 11)).val = regVal loW γ / 2 ^ 11 := by
  have h := LP1Proof.sum_testBit 12 (fun j ↦ γ (loW j)) 11
  rw [dif_pos (by omega), Nat.testBit_eq_decide_div_mod_eq] at h
  have hlt := regVal_lt loW γ
  change decide (regVal loW γ / 2 ^ 11 % 2 = 1) = decide (γ (loW 11) = 1) at h
  rcases LP1Spec.bit_cases (γ (loW 11)) with e | e
  · rw [e] at h ⊢
    have h2 : ¬ regVal loW γ / 2 ^ 11 % 2 = 1 := by
      intro h3
      rw [decide_eq_true h3] at h
      exact absurd h (by decide)
    have : (0 : ZMod 2).val = 0 := rfl
    omega
  · rw [e] at h ⊢
    have h3 : regVal loW γ / 2 ^ 11 % 2 = 1 := by
      by_contra h3
      rw [decide_eq_false h3] at h
      exact absurd h (by decide)
    have : (1 : ZMod 2).val = 1 := rfl
    omega

/-- **the data function of `horner_inner_fwd` in numbers** -/
theorem inner_g (β : BitAssignment 108) :
    regVal loW (LP1EProof.D.Horner.g β) = (regVal loW β + (passes.map (passAdd β)).sum) % 2 ^ 12 ∧
    regVal hiW (LP1EProof.D.Horner.g β) = (regVal hiW β + 2 ^ 6 -
      (regVal loW β + (passes.map (passAdd β)).sum) % 2 ^ 12 / 2 ^ 11) % 2 ^ 6 ∧
    ∀ w, (∀ i, loW i ≠ w) → (∀ i, hiW i ≠ w) → LP1EProof.D.Horner.g β w = β w := by
  obtain ⟨f1, f2⟩ := fold_lo passes β (fun p hp ↦ hp)
  have hg : LP1EProof.D.Horner.g β = LP1Spec.regWrite hiW
      ((regVal hiW (passes.foldl passStep β) + 2 ^ 6 -
        ((passes.foldl passStep β) (loW 11)).val) % 2 ^ 6) (passes.foldl passStep β) := rfl
  refine ⟨?_, ?_, fun w hlo hhi ↦ ?_⟩
  · rw [hg, regVal_congr loW _ (passes.foldl passStep β)
      (fun i ↦ regWrite_off hiW _ _ _ (fun j ↦ (lo_hi_off i j).symm)), f1]
  · rw [hg, regVal_regWrite hiW hiW_inj, Nat.mod_mod, lo_bit11, f1,
      regVal_congr hiW _ β (fun j ↦ f2 _ (fun i ↦ lo_hi_off i j))]
  · rw [hg, regWrite_off hiW _ _ _ hhi, f2 w hlo]

/-! ## The accumulator wires as the `lo` / `hi` registers -/

theorem loW_0 : loW (0 : Fin 12) = LP1ESpec.wq 93 := by decide
theorem loW_1 : loW (Fin.succ (0 : Fin 11)) = LP1ESpec.wq 81 := by decide
theorem loW_2 : loW (Fin.succ (Fin.succ (0 : Fin 10))) = LP1ESpec.wq 92 := by decide
theorem loW_3 : loW (Fin.succ (Fin.succ (Fin.succ (0 : Fin 9)))) = LP1ESpec.wq 91 := by decide
theorem loW_4 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 8))))) = LP1ESpec.wq 76 := by decide
theorem loW_5 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 7)))))) = LP1ESpec.wq 90 := by decide
theorem loW_6 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 6))))))) = LP1ESpec.wq 89 := by decide
theorem loW_7 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 5)))))))) = LP1ESpec.wq 88 := by decide
theorem loW_8 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 4))))))))) = LP1ESpec.wq 78 := by decide
theorem loW_9 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))))))))) = LP1ESpec.wq 80 := by decide
theorem loW_10 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))))))))) = LP1ESpec.wq 87 := by decide
theorem loW_11 : loW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))))))))) = LP1ESpec.wq 83 := by decide
theorem hiW_0 : hiW (0 : Fin 6) = LP1ESpec.wq 74 := by decide
theorem hiW_1 : hiW (Fin.succ (0 : Fin 5)) = LP1ESpec.wq 50 := by decide
theorem hiW_2 : hiW (Fin.succ (Fin.succ (0 : Fin 4))) = LP1ESpec.wq 73 := by decide
theorem hiW_3 : hiW (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))) = LP1ESpec.wq 64 := by decide
theorem hiW_4 : hiW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))) = LP1ESpec.wq 72 := by decide
theorem hiW_5 : hiW (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))) = LP1ESpec.wq 71 := by decide

/-- the 17 accumulator wires are the low 11 bits of `lo` followed by `hi` -/
theorem aWire_reg (γ : BitAssignment 108) :
    aWire γ = ((regVal loW γ % 2 ^ 11 : ℕ) : ℤ) + 2 ^ 11 * ((regVal hiW γ : ℕ) : ℤ) - 2 ^ 17 := by
  have b93 := ZMod.val_lt (γ (LP1ESpec.wq 93))
  have b81 := ZMod.val_lt (γ (LP1ESpec.wq 81))
  have b92 := ZMod.val_lt (γ (LP1ESpec.wq 92))
  have b91 := ZMod.val_lt (γ (LP1ESpec.wq 91))
  have b76 := ZMod.val_lt (γ (LP1ESpec.wq 76))
  have b90 := ZMod.val_lt (γ (LP1ESpec.wq 90))
  have b89 := ZMod.val_lt (γ (LP1ESpec.wq 89))
  have b88 := ZMod.val_lt (γ (LP1ESpec.wq 88))
  have b78 := ZMod.val_lt (γ (LP1ESpec.wq 78))
  have b80 := ZMod.val_lt (γ (LP1ESpec.wq 80))
  have b87 := ZMod.val_lt (γ (LP1ESpec.wq 87))
  have b83 := ZMod.val_lt (γ (LP1ESpec.wq 83))
  have b74 := ZMod.val_lt (γ (LP1ESpec.wq 74))
  have b50 := ZMod.val_lt (γ (LP1ESpec.wq 50))
  have b73 := ZMod.val_lt (γ (LP1ESpec.wq 73))
  have b64 := ZMod.val_lt (γ (LP1ESpec.wq 64))
  have b72 := ZMod.val_lt (γ (LP1ESpec.wq 72))
  have b71 := ZMod.val_lt (γ (LP1ESpec.wq 71))
  unfold aWire regVal
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero, loW_0, loW_1, loW_2, loW_3, loW_4, loW_5, loW_6, loW_7, loW_8, loW_9, loW_10, loW_11, hiW_0, hiW_1, hiW_2, hiW_3, hiW_4, hiW_5,
    Nat.reduceAdd, Nat.reducePow]
  push_cast
  omega

/-- **`horner_inner_fwd` computes the model's accumulator**: if before the block the `lo` / `hi`
registers hold `wLo w` / `wHi w`, the C2 wires hold `wC2 w` and wires 7–16 hold `zi`, then after it
the 17 accumulator wires hold `acc1Reg w zi` -/
theorem inner_model (β : BitAssignment 108) (hv : LP1EProof.D.Horner.valid β) (w zi : ℕ)
    (hlo : regVal loW β = wLo w) (hhi : regVal hiW β = wHi w) (hc : c2Wire β = wC2 w)
    (hz : ziWire β = zi) :
    aWire (brun G5P1Spec.Data.hornerInnerFwd β) = acc1Reg w zi := by
  rw [inner_run β hv, aWire_reg]
  obtain ⟨g1, g2, -⟩ := inner_g β
  have hP := passAdd_sdRows β
  rw [hc, hz] at hP
  rw [g1, g2, hlo, hhi]
  unfold acc1Reg hiReg loNeg loReg
  have hm : ((mconstNeg : ℕ) : ℤ) = 1023 := rfl
  rw [hm]
  generalize (passes.map (passAdd β)).sum = P at hP ⊢
  generalize sdRows (wC2 w) zi = S at hP ⊢
  generalize wLo w = L
  generalize wHi w = H
  split_ifs <;> omega

end A2BTProof
