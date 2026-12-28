/-
Copyright 2026 Jung Jun Park. Licensed under the Apache License, Version 2.0 (see LICENSE).

Proof of the LP2C statement (same theorem name as `LP2C/Statement.lean`). Proof: `LP2C/Glue.lean`
(`C.cell334`), from the symbolic cell structure (`Cell334`), the analytic block argument
(`Analytic`) and the kernel block check over j < 1024 (`Blocks`, no model output evaluated).
-/
module

public import QuantumComputationSpecs.A5MSpec.M.LP2C.Glue

@[expose] public section

namespace LP2Spec.M40

/-- **[LP2C] main theorem:** the integer model is accurate on the whole cell 334. -/
theorem lp2c_cell334 : AccurateOn 851969 917504 := C.cell334

end LP2Spec.M40
