/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Kickmix (kmx text) instructions and the fixed translation rule kmb block instruction list →
`DynamicCircuit ℕ n` (store representation).

Qubit `qk` ↦ wire `k`, classical bit `bk` ↦ store variable `k`.
* `R t ; CCX a b t` (adjacent, `a, b, t` distinct)      ↦ `DynamicCircuit.andCompute a b t` (4 T)
* `HMR q v ; CZ a c if v` (adjacent, same `v`, `a ≠ c`)  ↦ `DynamicCircuit.andUncompute v a c q` (=
  `H q ; measure v q ; qIf (σ v = 1) (X q ; CZ a c) skip`, the library's 0-T AND erasure)
* `HMR q v` (any other)   ↦ `hmrDeferred v q` = `H q ; measure v q ; qIf (σ v = 1) (X q) skip` —
  **the deferred measurement**: the outcome stays in store variable `v`, no phase fix-up.
* `CZ a c if v` (alone)   ↦ `qIf (σ v = 1) (CZ a c) skip`, `CZ a c = H c ; CNOT a c ; H c`
* `CX c t` ↦ `CNOT c t`;  `X q` ↦ `X q`;  `Z q` ↦ `Z q`;  `CZ a c` ↦ `CZ a c`
* `CCX a b t` (alone) ↦ primitive `TOFF` (counted as TOFF; does not occur in b_add_C0)
* `R q` (alone) ↦ `skip` (only valid where `q` is already `|0⟩`; does not occur in b_add_C0)
* a gate whose wires are not distinct ↦ `skip` (never occurs; checked by `wellFormed`)
-/
module

public import QuantumComputation.Circuits.Toffoli

@[expose] public section

namespace LP1Spec

/-- The kickmix instructions that occur in the LP1 blocks (kmx text names in comments). -/
inductive KInstr where
  | r (q : ℕ)                  -- `R q`
  | ccx (a b t : ℕ)            -- `CCX a b t`
  | cx (c t : ℕ)               -- `CX c t`
  | x (q : ℕ)                  -- `X q`
  | z (q : ℕ)                  -- `Z q`
  | cz (a c : ℕ)               -- `CZ a c`
  | hmr (q v : ℕ)              -- `HMR q bv`
  | czIf (a c v : ℕ)           -- `CZ a c if bv`
  deriving DecidableEq, Repr

namespace KInstr

/-- kmx text of one instruction (inverse of the parser used for the block data files). -/
def toKmx : KInstr → String
  | .r q => s!"R q{q}"
  | .ccx a b t => s!"CCX q{a} q{b} q{t}"
  | .cx c t => s!"CX q{c} q{t}"
  | .x q => s!"X q{q}"
  | .z q => s!"Z q{q}"
  | .cz a c => s!"CZ q{a} q{c}"
  | .hmr q v => s!"HMR q{q} b{v}"
  | .czIf a c v => s!"CZ q{a} q{c} if b{v}"

end KInstr

/-- kmx text of an instruction list, one instruction per line, each line ended by `\n`. -/
def kmxText (l : List KInstr) : String :=
  String.join (l.map fun i ↦ i.toKmx ++ "\n")

variable {n : ℕ}

/-- Deferred X-basis measurement-and-reset of `q` into store variable `v`: no phase fix-up. -/
def hmrDeferred (v : ℕ) (q : Wire n) : DynamicCircuit ℕ n :=
  .seq (.circuit (Circuit.H q))
    (.seq (.measure v (QRegister.singleton q))
      (.qIf (fun σ ↦ σ v = 1) (.circuit (Circuit.X q)) .identity))

/-- `CZ a c` as `H c ; CNOT a c ; H c` (0 T). -/
def czCirc (a c : Wire n) (h : a ≠ c) : Circuit n :=
  Circuit.seq (Circuit.H c) (Circuit.seq (Circuit.CNOT a c h) (Circuit.H c))

/-- Wire of a qubit index (`skip`-fallback is handled by the callers through `wellFormed`). -/
def wire? (k : ℕ) : Option (Wire n) := if h : k < n then some ⟨k, h⟩ else none

/-- Translation of one instruction on its own (no pattern with its neighbour). -/
def translate1 : KInstr → DynamicCircuit ℕ n
  | .r _ => .identity
  | .ccx a b t =>
      match wire? (n := n) a, wire? (n := n) b, wire? (n := n) t with
      | some a', some b', some t' =>
          if h : a' ≠ b' ∧ a' ≠ t' ∧ b' ≠ t' then .circuit (Circuit.TOFF a' b' t' h.1 h.2.1 h.2.2)
          else .identity
      | _, _, _ => .identity
  | .cx c t =>
      match wire? (n := n) c, wire? (n := n) t with
      | some c', some t' => if h : c' ≠ t' then .circuit (Circuit.CNOT c' t' h) else .identity
      | _, _ => .identity
  | .x q => match wire? (n := n) q with
      | some q' => .circuit (Circuit.X q')
      | none => .identity
  | .z q => match wire? (n := n) q with
      | some q' => .circuit (Circuit.Z q')
      | none => .identity
  | .cz a c =>
      match wire? (n := n) a, wire? (n := n) c with
      | some a', some c' => if h : a' ≠ c' then .circuit (czCirc a' c' h) else .identity
      | _, _ => .identity
  | .hmr q v => match wire? (n := n) q with
      | some q' => hmrDeferred v q'
      | none => .identity
  | .czIf a c v =>
      match wire? (n := n) a, wire? (n := n) c with
      | some a', some c' =>
          if h : a' ≠ c' then .qIf (fun σ ↦ σ v = 1) (.circuit (czCirc a' c' h)) .identity
          else .identity
      | _, _ => .identity

/-- `R t ; CCX a b t` ↦ `andCompute`, if the pattern applies. -/
def andComputeOf? (t a b t₂ : ℕ) : Option (DynamicCircuit ℕ n) :=
  if t = t₂ then
    match wire? (n := n) a, wire? (n := n) b, wire? (n := n) t with
    | some a', some b', some t' =>
        if h : a' ≠ t' ∧ b' ≠ t' ∧ a' ≠ b' then some (DynamicCircuit.andCompute a' b' t' h.1 h.2.1)
        else none
    | _, _, _ => none
  else none

/-- `HMR q v ; CZ a c if v` ↦ `andUncompute`, if the pattern applies. -/
def andUncomputeOf? (q v a c v₂ : ℕ) : Option (DynamicCircuit ℕ n) :=
  if v = v₂ then
    match wire? (n := n) q, wire? (n := n) a, wire? (n := n) c with
    | some q', some a', some c' =>
        if h : a' ≠ c' ∧ a' ≠ q' ∧ c' ≠ q' then some (DynamicCircuit.andUncompute v a' c' q' h.1)
        else none
    | _, _, _ => none
  else none

/-- Translation of the instruction `i` followed by the list `l` (structural recursion on `l`;
greedy left-to-right pairing of the two patterns). -/
def translateFrom : KInstr → List KInstr → DynamicCircuit ℕ n
  | i, [] => translate1 i
  | .r t, (.ccx a b t₂) :: rest =>
      match andComputeOf? (n := n) t a b t₂ with
      | some c =>
          match rest with
          | [] => c
          | k :: rest' => .seq c (translateFrom k rest')
      | none => .seq (translate1 (.r t)) (translateFrom (.ccx a b t₂) rest)
  | .hmr q v, (.czIf a c v₂) :: rest =>
      match andUncomputeOf? (n := n) q v a c v₂ with
      | some c' =>
          match rest with
          | [] => c'
          | k :: rest' => .seq c' (translateFrom k rest')
      | none => .seq (translate1 (.hmr q v)) (translateFrom (.czIf a c v₂) rest)
  | i, j :: rest => .seq (translate1 i) (translateFrom j rest)

/-- **The translation rule.** -/
def translate : List KInstr → DynamicCircuit ℕ n
  | [] => .identity
  | i :: rest => translateFrom i rest

/-! ## Syntactic statistics used by the equivalence check (computable, `#eval`-able) -/

/-- Number of translated `andCompute` / `andUncompute` / deferred HMR / other blocks. -/
structure TStats where
  andC : ℕ := 0
  andU : ℕ := 0
  hmrD : ℕ := 0
  single : ℕ := 0
  deriving Repr, DecidableEq

/-- Same left-to-right pairing as `translate`, counting which rule fired. -/
def tstats : List KInstr → TStats
  | [] => {}
  | .r t :: tl@(.ccx a b t₂ :: rest) =>
      match andComputeOf? (n := n) t a b t₂ with
      | some _ => let s := tstats rest; { s with andC := s.andC + 1 }
      | none => let s := tstats tl; { s with single := s.single + 1 }
  | .hmr q v :: tl@(.czIf a c v₂ :: rest) =>
      match andUncomputeOf? (n := n) q v a c v₂ with
      | some _ => let s := tstats rest; { s with andU := s.andU + 1 }
      | none => let s := tstats tl; { s with hmrD := s.hmrD + 1 }
  | .hmr _ _ :: rest => let s := tstats rest; { s with hmrD := s.hmrD + 1 }
  | _ :: rest => let s := tstats rest; { s with single := s.single + 1 }

/-- Every qubit index is a wire, every gate has distinct wires (so no `skip` fallback fires). -/
def KInstr.wellFormed (n : ℕ) : KInstr → Bool
  | .r q | .x q | .z q | .hmr q _ => q < n
  | .cx c t => c < n && t < n && c != t
  | .cz a c | .czIf a c _ => a < n && c < n && a != c
  | .ccx a b t => a < n && b < n && t < n && a != b && a != t && b != t

end LP1Spec
