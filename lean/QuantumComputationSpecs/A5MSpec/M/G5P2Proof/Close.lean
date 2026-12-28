/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

`body_closed` is the instance of the proved `G5P1Proof.chain_meas_core` at `body`, with `wfG N body`
(8 new segments by kernel `decide`, `G5P1Proof.wf_sliceC`) and `extDebt body = noDebt`
(`G5P2Proof.extDebt_eq_noDebt`: the read-before-write scan of the 29 parts,
`G5P2Proof/Scan0..10.lean`, `ScanAll.lean`).

The program is `translateG body`: the literal 53,656 kmx lines [52, 53708) of the circuit as 38,376
extended instructions (`Body.lean`; 8 new data segments + the frozen `G5P1Spec.sliceC`), compared
back to the kmx by SHA-256. The theorem has **no hypotheses**, an incoming debt `noDebt` and an
outgoing debt `noDebt`:

* valid inputs `bodyValid β` — `validG body outZero β = true` (`G5P1Spec/Sim.lean`): the run of the
  measurement-time simulator stays in the translation's domain (`R q` only on a 0 bit, no
  unconditional `Z`/`CZ`), and **every** record written in the body — the 133 deferred records, the
  never-read `b118` and the 1,056 measured erasures into `b0` — has residual 0, i.e. its
  measurement-time value is repaid by the body's own conditional phases;
* classical map `bodyMap = runG body` (X, CX, CCX on the bits; `HMR q v` resets `q`);
* written variables `bodyWr = wrG body` (`b0`–`b135` except `b133`);
* incoming debt `noDebt` — nothing is read before it is written (`#guard extVars body = []`);
* outgoing debt `noDebt` — nothing is left to a later block. So no record is left to a premise or to
  an incoming debt: generation, everything in between and repayment of all 133 records are inside
  the one literal list.

Scope: this is a statement about our block specification, on the valid-input set it defines. Outside
`bodyValid` the judgment claims nothing (`LP1Proof/Debt.lean`: the post-assertion is supported on
`imageOn S g` and the bound is on `basisMap S g`).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Core
public import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.WF
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.WFNew
public import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.ScanAll
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body
meta import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.Core
meta import QuantumComputationSpecs.A5MSpec.M.G5P1Proof.WF
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.WFNew
meta import QuantumComputationSpecs.A5MSpec.M.G5P2Proof.ScanAll

@[expose] public section

open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

namespace G5P2Spec.Close

open LP1Spec G5P1Spec G5P2Spec

/-- Valid inputs of the whole body: in the translation's domain, every record paid inside. -/
def bodyValid (β : BitAssignment N) : Prop := validG body outZero β = true

/-- Classical map of the whole body. -/
def bodyMap : BitAssignment N → BitAssignment N := runG body

/-- Store variables written by the whole body. -/
def bodyWr : ℕ → Prop := wrG body

/-- **`Close_` main theorem.**  The translated whole circuit body realizes its classical map on its
valid inputs with no incoming and no outgoing phase debt (`noDebt → noDebt`: all 133 deferred
records are generated and repaid inside), and the map is injective on the valid inputs. -/
theorem body_closed :
    RealizesWithDebt (translateG (n := N) body) bodyValid bodyMap bodyWr noDebt noDebt ∧
      (∀ β β', bodyValid β → bodyValid β' → bodyMap β = bodyMap β' → β = β') := by
  have hwf : wfG N body = true := by
    simp only [body, G5P2Spec.pre, G5P2Spec.post, walkLoad, G5P1Proof.wfG_append,
      G5P2Proof.wf_bAddY, G5P2Proof.wf_frontendUFwd, G5P2Proof.wf_gap0, G5P2Proof.wf_walkLoad0,
      G5P2Proof.wf_walkLoad1, G5P2Proof.wf_walkLoad2, G5P2Proof.wf_walkLoad3,
      G5P2Proof.wf_frontendURev, G5P1Proof.wf_sliceC, Bool.and_self]
  have h := G5P1Proof.chain_meas_core (n := N) body outZero bodyValid hwf (fun _ hβ ↦ hβ)
  rw [outDebt_zero, G5P2Proof.extDebt_eq_noDebt body G5P2Proof.scan_body] at h
  exact h

/-! ## Static facts about the bound constant (no `sorry`; `#guard` = evaluation) -/

set_option linter.hashCommand false

-- the program is the whole body: 53,656 kmx lines, 38,376 extended instructions
#guard kmxLineCount body = 53708 - 52
#guard body.length = 38376
-- no incoming-debt variable: no conditional phase reads a variable before it is written
#guard extVars body = []
-- written variables: `b0`–`b135` except `b133`
#guard ((hmrVars body).dedup.mergeSort (· ≤ ·)) = (List.range 136).filter (· ≠ 133)
-- the 133 deferred records, all generated and read inside the body
#guard (deferred body).length = 133
#guard ((deferred body).map (·.var)).mergeSort (· ≤ ·) =
  (List.range 136).filter (fun v ↦ v ≠ 0 ∧ v ≠ 118 ∧ v ≠ 133)
#guard deferredPerSeg.map (·.2) =
  [0, 0, 0, 20, 16, 13, 31, 23, 0, 0, 0, 0, 3, 0, 0, 0, 0, 24, 3, 0]
-- well-formed (every wire `< 108`, distinct gate wires)
#guard wfG N body

end G5P2Spec.Close

#print axioms G5P2Spec.Close.body_closed
