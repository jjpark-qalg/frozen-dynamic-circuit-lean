/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Static checks on the circuit data, by Lean's evaluator (`#guard`).  They are tests, not theorems.

* line counts of the segments and of `body`; `body` is the concatenation of the 20 segments, and no
  adjacent pair is split by a segment boundary;
* pairing statistics: 1,138 temporary ANDs, 1,056 immediately corrected measurements, 134 other
  measurements (133 deferred records and `b118`, which is never read), 7,640 bracketed conditional
  phases, no unpaired `CCX` or reset, no unconditional `Z`/`CZ`;
* gate counts per segment and of the whole body;
* the records: 1,190 measurements, no conditional phase before the measurement it reads, and the 133
  deferred records by the segment that opens them (80, 23, 3, 24 and 3).
-/
import QuantumComputationSpecs.A5MSpec.M.G5P2Spec.Body

set_option linter.hashCommand false

namespace G5P2Spec.Check

open LP1Spec G5P1Spec G5P2Spec G5P2Spec.Data

/-! ## kmx line counts -/
#guard kmxLineCount bAddY = 289 - 52
#guard kmxLineCount frontendUFwd = 433 - 289
#guard kmxLineCount gap0 = 437 - 433
#guard kmxLineCount walkLoad0 = 3021 - 437
#guard kmxLineCount walkLoad1 = 5605 - 3021
#guard kmxLineCount walkLoad2 = 8189 - 5605
#guard kmxLineCount walkLoad3 = 10774 - 8189
#guard kmxLineCount walkLoad = 10774 - 437
#guard kmxLineCount pre = 10774 - 52
#guard kmxLineCount sliceC = 53516 - 10774
#guard kmxLineCount frontendURev = 53708 - 53516
#guard kmxLineCount body = 53708 - 52
#guard kmxLineCount body = 53656
#guard body.length = 38376
#guard segBounds.map (·.2) =
  [(52, 289), (289, 433), (433, 437), (437, 3021), (3021, 5605), (5605, 8189), (8189, 10774),
   (10774, 11263), (11263, 11644), (11644, 11645), (11645, 13756), (13756, 22212),
   (22212, 27551), (27551, 27576), (27576, 29747), (29747, 30128), (30128, 30131),
   (30131, 30156), (30156, 53516), (53516, 53708)]

/-! ## `body` is the concatenation of the segments; no pair straddles a boundary -/
#guard body = (bodySegs.map (·.2)).flatten
#guard noPairChain (bodySegs.map (·.2))
#guard noPairAcross pre sliceC
#guard noPairAcross sliceC post

/-! ## Translation statistics (same left-to-right pairing as `translateG`) -/
#guard gstats (n := N) body =
  { andC := 1138, andU := 1056, hmrD := 134, condZ := 1454, condCZ := 6186,
    loneCCX := 0, loneR := 0, loneCZif := 0, other := 1952 + 24262 }
#guard gstats (n := N) bAddY = { andC := 24, andU := 24, other := 141 }
#guard gstats (n := N) frontendUFwd = { andC := 23, andU := 23, other := 48 + 4 }
#guard gstats (n := N) gap0 = { other := 4 }
#guard gstats (n := N) walkLoad = { andC := 342, andU := 262, hmrD := 80, other := 8517 + 532 }
#guard gstats (n := N) frontendURev = { andC := 23, andU := 23, other := 48 + 52 }
-- three intervals: [52, 437), [437, 53516), [53516, 53708)
#guard gstats (n := N) (bAddY ++ frontendUFwd ++ gap0) = { andC := 47, andU := 47, other := 189 + 8 }
#guard gstats (n := N) (walkLoad ++ sliceC) =
  { andC := 1068, andU := 986, hmrD := 134, condZ := 1454, condCZ := 6186, other := 24025 + 1892 }

/-! ## Well-formedness and no unconditional phase -/
#guard wfG N body
#guard bodySegs.all fun p ↦ wfG N p.2
#guard body.all fun
  | .base (.z _) | .base (.cz _ _) => false
  | _ => true

/-! ## Cost (static value of `Cost.body_count_T` / `Cost.body_count_TOFF`) -/
#guard (translateG (n := N) body).count PrimitiveGate.T = 4552
#guard (translateG (n := N) body).count PrimitiveGate.TOFF = 0
#guard 4 * (gstats (n := N) body).andC = 4552
-- per segment, in circuit order (sum 4552)
#guard (bodySegs.map fun p ↦ (translateG (n := N) p.2).count PrimitiveGate.T) =
  [96, 92, 0, 372, 340, 336, 320, 180, 212, 0, 280, 1296, 80, 0, 280, 212, 0, 0, 364, 92]
#guard (bodySegs.map fun p ↦ (translateG (n := N) p.2).count PrimitiveGate.TOFF) =
  List.replicate 20 0
#guard [96, 92, 0, 372, 340, 336, 320, 180, 212, 0, 280, 1296, 80, 0, 280, 212, 0, 0, 364, 92].sum
  = 4552

/-! ## The record ledger -/
-- nothing is read before it is written: no incoming-debt variable
#guard extVars body = []
#guard orphanReads body = 0
-- store variables: `b0`–`b135` (136 bits), all but `b133` written
#guard varBound body = 136
#guard ((hmrVars body).dedup.mergeSort (· ≤ ·)) = (List.range 136).filter (· ≠ 133)
-- 1,190 HMR events = 1,056 measured erasures into `b0` + 134 single writes
#guard (ledger body).length = 1190
#guard (hmrVars body).count 0 = 1056
#guard ((onceVars body).mergeSort (· ≤ ·)) = (List.range 136).filter (fun v ↦ v ≠ 0 ∧ v ≠ 133)
-- every event on `b0` is an immediate erasure (one adjacent read, nothing later)
#guard ((ledger body).filter (·.var = 0)).all fun r ↦ r.adj = 1 ∧ r.later = 0
-- the 134 single writes: 133 deferred records + `b118` (never read)
#guard ((ledger body).filter (·.var ≠ 0)).all fun r ↦ r.adj = 0
#guard (deferred body).length = 133
#guard ((deferred body).map (·.var)).mergeSort (· ≤ ·) =
  (List.range 136).filter (fun v ↦ v ≠ 0 ∧ v ≠ 118 ∧ v ≠ 133)
#guard ((ledger body).filter fun r ↦ r.adj = 0 ∧ r.later = 0).map (fun r ↦ (r.var, r.line + 52)) =
  [(118, 30142)]
-- repayments of the deferred records = all 7,640 bracket phases
#guard ((deferred body).map (·.later)).sum = 7640
-- generation segment of the 133 deferred records
#guard deferredPerSeg.map (·.2) =
  [0, 0, 0, 20, 16, 13, 31, 23, 0, 0, 0, 0, 3, 0, 0, 0, 0, 24, 3, 0]
#guard 20 + 16 + 13 + 31 = 80
-- by variable: walk_load b1–b80, b_add_C0 b81–b103, guard_restore b104–b106,
-- unlookup b107–b131 (b118 unread), joint_walk b132 b134 b135
#guard ((onceVars walkLoad).mergeSort (· ≤ ·)) = (List.range 81).tail
#guard ((onceVars pre).mergeSort (· ≤ ·)) = (List.range 81).tail
#guard ((onceVars sliceC).mergeSort (· ≤ ·)) =
  (List.range 136).filter (fun v ↦ 81 ≤ v ∧ v ≠ 133)
#guard (hmrVars post).dedup = [0]
-- the frozen slice alone still has the 80 walk_load records as incoming debt; `body` has none
#guard ((extVars sliceC).mergeSort (· ≤ ·)) = (List.range 81).tail
#guard extVars (pre ++ sliceC) = []

end G5P2Spec.Check
