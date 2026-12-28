/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

The check of the table word and of the window on truth tables (definitions only; the soundness
theorem is in `WordSound.lean`, the 128 kernel evaluations in `WordCases*.lean`).

* `hpre3 K h M` — as `HybPre.hpre`, but the last part stops after barrel_fwd · gap (state `m3b` of
  `EvalWord.lean`, before `horner_inner_fwd`).
* `chkS` — on the truth tables of one case: the front-end register `u` (wires 0–23 after the front
  end) selects a *region* (one of the 342 cells: `u / 2^w = q`, a dyadic interval; or the flag path
  with the parity of `u` bits 18, 19, 21, 22). The regions cover every key, and on every region the
  word wires hold the bits of the region's word (a constant) and the window wire `k` equals the `u`
  wire `zSrc[v][k]`. A region whose indicator table is 0 (no key of the case is in it) is skipped.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.HybPre

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof A2BTSpec
open LP2Spec.M40 (rowStart rowW rowOff rowV zSrc)
open G4BrSpec (cellWord wC0 wLo wHi)

/-- the chunks of barrel_fwd · gap -/
def ch2a : List (List GInstr) :=
  [G5P1Spec.Data.barrelFwd_00, G5P1Spec.Data.barrelFwd_01, G5P1Spec.Data.gap1_00]

/-- the hybrid states after the front end, before `b_add_C0` and after barrel_fwd · gap, for the
case `h` -/
def hpre3 (K h M : ℕ) : Option (HS × HS × HS) :=
  match hruns (2 ^ (2 ^ K) - 1) M
      [G5P2Spec.Data.bAddY_00, G5P2Spec.Data.frontendUFwd_00, G5P2Spec.Data.gap0_00] (hinit K h) with
  | none => none
  | some s0 =>
      match hruns (2 ^ (2 ^ K) - 1) M (ch1.drop 2) s0 with
      | none => none
      | some s1 =>
          match hruns (2 ^ (2 ^ K) - 1) M chunksC0 s1 with
          | none => none
          | some s2 =>
              match hruns (2 ^ (2 ^ K) - 1) M ch2a
                  { s2 with w := set7 (set7 s2.w 102 fz) 107 fz } with
              | none => none
              | some s3 => some (s0, s1, s3)

/-- truth table of wire `w` -/
def tw (s : HS) (w : ℕ) : ℕ := (get7 s.w w).1

/-- end of row `r` (start of the next row, or `2^23`) -/
def rowEnd (r : ℕ) : ℕ := if r + 1 < 80 then rowStart.getD (r + 1) 0 else 2 ^ 23

/-- number of cells of row `r` -/
def rowCnt (r : ℕ) : ℕ := (rowEnd r - rowStart.getD r 0) / 2 ^ rowW.getD r 0

/-- indicator table of `u / 2^w = q` (`u` = the 24-bit register whose bit tables are `U`) -/
def indT (ones : ℕ) (U : ℕ → ℕ) (w q : ℕ) : ℕ :=
  (List.range (24 - w)).foldl
    (fun acc j ↦ acc &&& (if q.testBit j then U (w + j) else ones ^^^ U (w + j))) ones

/-- the regions `(indicator, word, barrel control)`: the two flag regions, then the 342 cells -/
def regions (ones : ℕ) (U : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (U 23 &&& (U 18 ^^^ U 19 ^^^ U 21 ^^^ U 22), 0, 2) ::
  (U 23 &&& (ones ^^^ (U 18 ^^^ U 19 ^^^ U 21 ^^^ U 22)), 0, 0) ::
  (List.range 80).flatMap fun r ↦ (List.range (rowCnt r)).map fun m ↦
    (indT ones U (rowW.getD r 0) (rowStart.getD r 0 / 2 ^ rowW.getD r 0 + m),
      cellWord.getD (rowOff.getD r 0 + m) 0, rowV.getD r 0)

def cst (ones : ℕ) (b : Bool) : ℕ := bif b then ones else 0

def c0L : List ℕ := [79, 98, 97, 67, 83, 96, 95, 94, 60, 62, 61, 66, 65, 99, 75, 59, 58, 56, 102, 103, 54, 104, 105]
def tlL : List ℕ := [75, 77, 82]
def loL : List ℕ := [93, 81, 92, 91, 76, 90, 89, 88, 78, 80, 87, 83]
def hiL : List ℕ := [74, 50, 73, 64, 72, 71]
def c2L : List ℕ := [70, 86, 85, 84, 63, 57, 69]
def zL : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- on the region `ind`, wire `ws[j]` of `s` holds bit `j` of `x` -/
def fieldOK (ones ind : ℕ) (s : HS) (ws : List ℕ) (x : ℕ) : Bool :=
  (List.range ws.length).all fun j ↦ (ind &&& (tw s (ws.getD j 0) ^^^ cst ones (x.testBit j))) == 0

/-- on the region `ind`, window wire `k + 1` equals the `u` wire `zSrc[v][k]` -/
def zOK (ind : ℕ) (U : ℕ → ℕ) (s3 : HS) (v : ℕ) : Bool :=
  (List.range 16).all fun k ↦
    decide ((zSrc.getD v #[]).getD k 0 < 23) &&
      (ind &&& (tw s3 (k + 1) ^^^ U ((zSrc.getD v #[]).getD k 0))) == 0

def regOK (ones : ℕ) (U : ℕ → ℕ) (s1 s3 : HS) (r : ℕ × ℕ × ℕ) : Bool :=
  fieldOK ones r.1 s1 c0L (wC0 r.2.1) && fieldOK ones r.1 s3 tlL (2 * (r.2.1 / 2 ^ 23 % 4)) &&
  fieldOK ones r.1 s3 loL (wLo r.2.1) && fieldOK ones r.1 s3 hiL (wHi r.2.1) &&
  fieldOK ones r.1 s3 c2L (r.2.1 / 2 ^ 43 % 2 ^ 7) && zOK r.1 U s3 r.2.2

/-- the wires `ws` are pure truth tables -/
def pureOK (s : HS) (ws : List ℕ) : Bool := ws.all fun w ↦ (get7 s.w w).2 == 0

def chkS (ones : ℕ) (s0 s1 s3 : HS) : Bool :=
  pureOK s0 (List.range 24) && pureOK s1 c0L && pureOK s3 (zL ++ tlL ++ loL ++ hiL ++ c2L) &&
  ((regions ones (tw s0)).foldl (fun acc r ↦ acc ||| r.1) 0 == ones) &&
  (regions ones (tw s0)).all fun r ↦ r.1 == 0 || regOK ones (tw s0) s1 s3 r

/-- the whole check for the case `h` -/
def chkW (K h M : ℕ) : Bool :=
  match hpre3 K h M with
  | none => false
  | some (s0, s1, s3) => chkS (2 ^ (2 ^ K) - 1) s0 s1 s3

end A2BTProof
