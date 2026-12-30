# What is not proved

* **The Lean list is the circuit file.** This is checked by hashing and testing, not by a theorem
  (`scripts/check_circuit_data.sh`). The conversion of the binary file to text relies on the kickmix library.
* **The translation is the circuit format.** `translateG` is our reading of the format. No theorem relates it to the
  simulator of the format; the classical run was compared with that simulator on sampled inputs only.
* **The boundary audit** in the paper is a measurement by Python programs, not a Lean theorem. The programs are not in
  this repository.
* **The reduction to a reversible circuit** (Appendix B.2 of the paper) is proved on paper only.
* **Scope.** One circuit, at 25-bit precision. The chain rule covers the circuit's gate set only; the
  instruction list may contain no Hadamard gate. At other precisions a generic table circuit is used, and its cost is
  not bounded.
* **Form of the solution.** The benchmark's rule documents that we read do not say whether each of these choices is
  intended; the judging tool accepts them.
  * Two open definitions are filled by `noncomputable abbrev`, and two abbreviations of the problem file carry the
    keyword `noncomputable`.
  * The definitions of the problem file that precede the open ones sit in a shared module, `A5MSpec/Prelude.lean`.
  * The program stores all measurement outcomes in one classical variable, as a tree, and branches on the precision.
  * The solution spans 544 modules, two of which use `meta import`.
* **Deliberate `sorry`.** `A5MExtra/M/G5WalkSpec/Chain.lean` and `Blocks.lean` record three false statements, whose
  proofs are `sorry`; the files in `facts_g5walka/` prove their negations. No other file here contains `sorry`, and
  nothing in the benchmark solution imports these two.
* **History.** The circuit was fixed before any proof of it, but an earlier circuit of the same project had already been
  treated in Lean, and that work was available when the present circuit was generated.

The generator of the circuit and the search that led to it are not part of this repository.
