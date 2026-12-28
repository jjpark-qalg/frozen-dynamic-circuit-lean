/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Model accuracy for z40 only, restricted to the cell ranges; that the circuit computes the model is proved elsewhere.
Uses the L-P2 definition `LP2Spec.M40.AccurateOn lo hi` unchanged. Proof of `StatementAll.lean`:
chains the 81 cell theorems `band_c<cid>` (bundle solutions) by `union'`.
-/
module

public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB00
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB01
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB02
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB03
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB04
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB05
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB06
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB07
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB08
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB09
public import QuantumComputationSpecs.A5MProof.M.G7Band.SolutionB10

@[expose] public section

set_option linter.style.longLine false

namespace LP2Spec.M40.G7B

theorem band_all : AccurateOn 8368129 8388608 := by
  have h0 := band_c80
  have h1 := union' h0 band_c79 (by norm_num)
  have h2 := union' h1 band_c78 (by norm_num)
  have h3 := union' h2 band_c77 (by norm_num)
  have h4 := union' h3 band_c76 (by norm_num)
  have h5 := union' h4 band_c75 (by norm_num)
  have h6 := union' h5 band_c74 (by norm_num)
  have h7 := union' h6 band_c73 (by norm_num)
  have h8 := union' h7 band_c72 (by norm_num)
  have h9 := union' h8 band_c71 (by norm_num)
  have h10 := union' h9 band_c70 (by norm_num)
  have h11 := union' h10 band_c69 (by norm_num)
  have h12 := union' h11 band_c68 (by norm_num)
  have h13 := union' h12 band_c67 (by norm_num)
  have h14 := union' h13 band_c66 (by norm_num)
  have h15 := union' h14 band_c65 (by norm_num)
  have h16 := union' h15 band_c64 (by norm_num)
  have h17 := union' h16 band_c63 (by norm_num)
  have h18 := union' h17 band_c62 (by norm_num)
  have h19 := union' h18 band_c61 (by norm_num)
  have h20 := union' h19 band_c60 (by norm_num)
  have h21 := union' h20 band_c59 (by norm_num)
  have h22 := union' h21 band_c58 (by norm_num)
  have h23 := union' h22 band_c57 (by norm_num)
  have h24 := union' h23 band_c56 (by norm_num)
  have h25 := union' h24 band_c55 (by norm_num)
  have h26 := union' h25 band_c54 (by norm_num)
  have h27 := union' h26 band_c53 (by norm_num)
  have h28 := union' h27 band_c52 (by norm_num)
  have h29 := union' h28 band_c51 (by norm_num)
  have h30 := union' h29 band_c50 (by norm_num)
  have h31 := union' h30 band_c49 (by norm_num)
  have h32 := union' h31 band_c48 (by norm_num)
  have h33 := union' h32 band_c47 (by norm_num)
  have h34 := union' h33 band_c46 (by norm_num)
  have h35 := union' h34 band_c45 (by norm_num)
  have h36 := union' h35 band_c44 (by norm_num)
  have h37 := union' h36 band_c43 (by norm_num)
  have h38 := union' h37 band_c42 (by norm_num)
  have h39 := union' h38 band_c41 (by norm_num)
  have h40 := union' h39 band_c40 (by norm_num)
  have h41 := union' h40 band_c39 (by norm_num)
  have h42 := union' h41 band_c38 (by norm_num)
  have h43 := union' h42 band_c37 (by norm_num)
  have h44 := union' h43 band_c36 (by norm_num)
  have h45 := union' h44 band_c35 (by norm_num)
  have h46 := union' h45 band_c34 (by norm_num)
  have h47 := union' h46 band_c33 (by norm_num)
  have h48 := union' h47 band_c32 (by norm_num)
  have h49 := union' h48 band_c31 (by norm_num)
  have h50 := union' h49 band_c30 (by norm_num)
  have h51 := union' h50 band_c29 (by norm_num)
  have h52 := union' h51 band_c28 (by norm_num)
  have h53 := union' h52 band_c27 (by norm_num)
  have h54 := union' h53 band_c26 (by norm_num)
  have h55 := union' h54 band_c25 (by norm_num)
  have h56 := union' h55 band_c24 (by norm_num)
  have h57 := union' h56 band_c23 (by norm_num)
  have h58 := union' h57 band_c22 (by norm_num)
  have h59 := union' h58 band_c21 (by norm_num)
  have h60 := union' h59 band_c20 (by norm_num)
  have h61 := union' h60 band_c19 (by norm_num)
  have h62 := union' h61 band_c18 (by norm_num)
  have h63 := union' h62 band_c17 (by norm_num)
  have h64 := union' h63 band_c16 (by norm_num)
  have h65 := union' h64 band_c15 (by norm_num)
  have h66 := union' h65 band_c14 (by norm_num)
  have h67 := union' h66 band_c13 (by norm_num)
  have h68 := union' h67 band_c12 (by norm_num)
  have h69 := union' h68 band_c11 (by norm_num)
  have h70 := union' h69 band_c10 (by norm_num)
  have h71 := union' h70 band_c9 (by norm_num)
  have h72 := union' h71 band_c8 (by norm_num)
  have h73 := union' h72 band_c7 (by norm_num)
  have h74 := union' h73 band_c6 (by norm_num)
  have h75 := union' h74 band_c5 (by norm_num)
  have h76 := union' h75 band_c4 (by norm_num)
  have h77 := union' h76 band_c3 (by norm_num)
  have h78 := union' h77 band_c2 (by norm_num)
  have h79 := union' h78 band_c1 (by norm_num)
  have h80 := union' h79 band_c0 (by norm_num)
  exact h80

end LP2Spec.M40.G7B

#print axioms LP2Spec.M40.G7B.band_all
