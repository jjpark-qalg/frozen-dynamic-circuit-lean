/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

A **hybrid checked simulator** for the extended instruction lists — truth tables over the low `K`
bits of the code on wires 0–24, and symbolic atoms for everything that depends on the `b` register.
Definitions only; the soundness theorem is in `HybSound.lean`.

A wire value is a `Form = (tt, sym)`: `tt` is a truth table (bit `u` = the value for the key `u`, `u
< 2^K`), `sym` a bit mask of atoms: atom `i < 25` is the input bit `b_i`, atom `25 + k` is the
`k`-th product `f · g` of two earlier forms (list `T`, newest first). The value is `tt[u] + Σ_{j ∈
sym} atom_j`. `step` mirrors the simulator `G5P1Spec.SimSt.step` (bits, written flags, residuals,
domain flag) and returns `none` when a condition of the simulator cannot be established
syntactically.
-/
module

public import QuantumComputationSpecs.A5MProof.M.A2BTProof.RunTools

@[expose] public section

set_option linter.style.longLine false

namespace A2BTProof

open LP1Spec G5P1Spec G5P1Proof

/-- a value: truth table and atom mask -/
abbrev Form := ℕ × ℕ

/-! ## Fixed-depth tries of forms (nested pairs; depth `d` holds `2^d` forms) -/

abbrev T0 := Form
def get0 (t : T0) (_ : ℕ) : Form := t
def set0 (_ : T0) (_ : ℕ) (x : Form) : T0 := x
def zt0 : T0 := (0, 0)

abbrev T1 := T0 × T0
def get1 (t : T1) (i : ℕ) : Form := bif Nat.ble 1 i then get0 t.2 (i - 1) else get0 t.1 i
def set1 (t : T1) (i : ℕ) (x : Form) : T1 :=
  bif Nat.ble 1 i then (t.1, set0 t.2 (i - 1) x) else (set0 t.1 i x, t.2)
def zt1 : T1 := (zt0, zt0)

abbrev T2 := T1 × T1
def get2 (t : T2) (i : ℕ) : Form := bif Nat.ble 2 i then get1 t.2 (i - 2) else get1 t.1 i
def set2 (t : T2) (i : ℕ) (x : Form) : T2 :=
  bif Nat.ble 2 i then (t.1, set1 t.2 (i - 2) x) else (set1 t.1 i x, t.2)
def zt2 : T2 := (zt1, zt1)

abbrev T3 := T2 × T2
def get3 (t : T3) (i : ℕ) : Form := bif Nat.ble 4 i then get2 t.2 (i - 4) else get2 t.1 i
def set3 (t : T3) (i : ℕ) (x : Form) : T3 :=
  bif Nat.ble 4 i then (t.1, set2 t.2 (i - 4) x) else (set2 t.1 i x, t.2)
def zt3 : T3 := (zt2, zt2)

abbrev T4 := T3 × T3
def get4 (t : T4) (i : ℕ) : Form := bif Nat.ble 8 i then get3 t.2 (i - 8) else get3 t.1 i
def set4 (t : T4) (i : ℕ) (x : Form) : T4 :=
  bif Nat.ble 8 i then (t.1, set3 t.2 (i - 8) x) else (set3 t.1 i x, t.2)
def zt4 : T4 := (zt3, zt3)

abbrev T5 := T4 × T4
def get5 (t : T5) (i : ℕ) : Form := bif Nat.ble 16 i then get4 t.2 (i - 16) else get4 t.1 i
def set5 (t : T5) (i : ℕ) (x : Form) : T5 :=
  bif Nat.ble 16 i then (t.1, set4 t.2 (i - 16) x) else (set4 t.1 i x, t.2)
def zt5 : T5 := (zt4, zt4)

abbrev T6 := T5 × T5
def get6 (t : T6) (i : ℕ) : Form := bif Nat.ble 32 i then get5 t.2 (i - 32) else get5 t.1 i
def set6 (t : T6) (i : ℕ) (x : Form) : T6 :=
  bif Nat.ble 32 i then (t.1, set5 t.2 (i - 32) x) else (set5 t.1 i x, t.2)
def zt6 : T6 := (zt5, zt5)

abbrev T7 := T6 × T6
def get7 (t : T7) (i : ℕ) : Form := bif Nat.ble 64 i then get6 t.2 (i - 64) else get6 t.1 i
def set7 (t : T7) (i : ℕ) (x : Form) : T7 :=
  bif Nat.ble 64 i then (t.1, set6 t.2 (i - 64) x) else (set6 t.1 i x, t.2)
def zt7 : T7 := (zt6, zt6)

abbrev T8 := T7 × T7
def get8 (t : T8) (i : ℕ) : Form := bif Nat.ble 128 i then get7 t.2 (i - 128) else get7 t.1 i
def set8 (t : T8) (i : ℕ) (x : Form) : T8 :=
  bif Nat.ble 128 i then (t.1, set7 t.2 (i - 128) x) else (set7 t.1 i x, t.2)
def zt8 : T8 := (zt7, zt7)

/-- state of the hybrid simulator: wire forms (depth 7), residual forms per store variable
(depth 8), mask of written variables, product atoms (newest first) -/
structure HS where
  w : T7
  r : T8
  wr : ℕ
  T : List (Form × Form)

def fz : Form := (0, 0)
def fxor (f g : Form) : Form := (f.1 ^^^ g.1, f.2 ^^^ g.2)
def fisz (f : Form) : Bool := f.1 == 0 && f.2 == 0

/-- look up product atom `j` in a list of `k` atoms, newest first -/
def look : List (Form × Form) → ℕ → Option (Form × Form)
  | [], _ => none
  | d :: T, j => if j = T.length then some d else look T j

/-- the product of two forms: a truth table if both are pure, otherwise a new atom -/
def hmul (s : HS) (fa fb : Form) : Form × List (Form × Form) :=
  if fa.2 == 0 && fb.2 == 0 then ((fa.1 &&& fb.1, 0), s.T)
  else ((0, 2 ^ (25 + s.T.length)), (fa, fb) :: s.T)

/-- is the residual form `rv` exactly the product atom `j`, and is that atom `fa · fc`? -/
def hpay2 (T : List (Form × Form)) (rv fa fc : Form) (j : ℕ) : Bool :=
  match look T j with
  | some d =>
      rv.1 == 0 && rv.2 == 2 ^ (25 + j) && d.1.1 == fa.1 && d.1.2 == fa.2 && d.2.1 == fc.1 &&
        d.2.2 == fc.2
  | none => false

/-- a conditional phase of the product `fa · fc` on variable `v` -/
def hpay (s : HS) (v : ℕ) (fa fc : Form) : Option HS :=
  if s.wr.testBit v then
    if fa.2 == 0 && fc.2 == 0 then
      some { s with r := set8 s.r v (fxor (get8 s.r v) (fa.1 &&& fc.1, 0)) }
    else if hpay2 s.T (get8 s.r v) fa fc ((get8 s.r v).2.log2 - 25) then
      some { s with r := set8 s.r v fz }
    else none
  else some s

/-- one instruction (`ones` = the all-ones truth table, `M` = bound on the store variables) -/
def hstep (ones M : ℕ) (s : HS) : GInstr → Option HS
  | .base (.r q) => if q < 108 ∧ fisz (get7 s.w q) = true then some s else none
  | .base (.cx c t) =>
      if c < 108 ∧ t < 108 then
        some { s with w := set7 s.w t (fxor (get7 s.w t) (get7 s.w c)) }
      else none
  | .base (.x q) =>
      if q < 108 then some { s with w := set7 s.w q (fxor (get7 s.w q) (ones, 0)) } else none
  | .base (.ccx a b t) =>
      if a < 108 ∧ b < 108 ∧ t < 108 then
        let p := hmul s (get7 s.w a) (get7 s.w b)
        some { s with w := set7 s.w t (fxor (get7 s.w t) p.1), T := p.2 }
      else none
  | .base (.hmr q v) =>
      if q < 108 ∧ v < M ∧ (s.wr.testBit v = false ∨ fisz (get8 s.r v) = true) then
        some { w := set7 s.w q fz, r := set8 s.r v (get7 s.w q), wr := s.wr ||| 2 ^ v, T := s.T }
      else none
  | .base (.czIf a c v) =>
      if a < 108 ∧ c < 108 ∧ v < M then hpay s v (get7 s.w a) (get7 s.w c) else none
  | .condCZ a c v =>
      if a < 108 ∧ c < 108 ∧ v < M then hpay s v (get7 s.w a) (get7 s.w c) else none
  | .condZ q v =>
      if q < 108 ∧ v < M then
        if s.wr.testBit v then some { s with r := set8 s.r v (fxor (get8 s.r v) (get7 s.w q)) }
        else some s
      else none
  | .base (.z _) => none
  | .base (.cz _ _) => none

/-- run a list -/
def hrun (ones M : ℕ) : List GInstr → HS → Option HS
  | [], s => some s
  | i :: l, s =>
      match hstep ones M s i with
      | some s' => hrun ones M l s'
      | none => none

/-- run a list of chunks -/
def hruns (ones M : ℕ) : List (List GInstr) → HS → Option HS
  | [], s => some s
  | c :: cs, s =>
      match hrun ones M c s with
      | some s' => hruns ones M cs s'
      | none => none

/-! ## Truth tables of the key bits -/

/-- truth table over `n` variables of variable `i` -/
def tb : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i =>
      if i = n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n) else tb n i ||| (tb n i <<< (2 ^ n))

/-- form of code wire `i < 25` for the keys whose bits `K ..< 25` are the bits of `h`: the variable
`i` if `i < K`, a constant otherwise -/
def cform (K h i : ℕ) : Form :=
  if i < K then (tb K i, 0) else if h.testBit (i - K) then (2 ^ (2 ^ K) - 1, 0) else fz

def feq (f g : Form) : Bool := f.1 == g.1 && f.2 == g.2

/-- initial state for the case `h`: wires 0–24 the code forms, wires 25–49 the atoms `b_i`, work
wires 0 -/
def hinit (K h : ℕ) : HS :=
  let w1 := (List.range 25).foldl (fun t i ↦ set7 t (0 + i) (cform K h i)) zt7
  let w2 := (List.range 25).foldl (fun t i ↦ set7 t (25 + i) ((0, 2 ^ i) : Form)) w1
  { w := w2, r := zt8, wr := 0, T := [] }

/-- final check: no open residual, wires 0–24 back to the input code, work wires 0 -/
def hfinal (K h M : ℕ) (s : HS) : Bool :=
  (List.range M).all (fun v ↦ fisz (get8 s.r v)) &&
  (List.range 25).all (fun i ↦ feq (get7 s.w i) (cform K h i)) &&
  (List.range 58).all (fun i ↦ fisz (get7 s.w (50 + i)))

/-- the whole check for one case `h`: the chunks before `b_add_C0`, the six scratch wires of
`b_add_C0` are 0, `b_add_C0`, wires 102 and 107 are replaced by 0 (two facts of the L-P1
proof of `b_add_C0`, see `C0Bridge.lean`), the remaining chunks, the final check -/
def hpipe (K h M : ℕ) (pre c0 rest : List (List GInstr)) : Bool :=
  match hruns (2 ^ (2 ^ K) - 1) M pre (hinit K h) with
  | none => false
  | some s1 =>
      (fisz (get7 s1.w 51) && fisz (get7 s1.w 52) && fisz (get7 s1.w 53) &&
        fisz (get7 s1.w 101) && fisz (get7 s1.w 106) && fisz (get7 s1.w 107)) &&
      match hruns (2 ^ (2 ^ K) - 1) M c0 s1 with
      | none => false
      | some s2 =>
          match hruns (2 ^ (2 ^ K) - 1) M rest { s2 with w := set7 (set7 s2.w 102 fz) 107 fz } with
          | none => false
          | some s3 => hfinal K h M s3

end A2BTProof
