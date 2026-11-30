/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Bridge.Tao

/-!
# Axiom Audit for `Bridge.Tao`

Verifies in the Lean kernel (`collectAxioms`) that `TaoCollatz.tao_collatz`,
`TaoCollatz.tao_collatz_quantitative`, and all theorems in `SolveCollatz.Bridge` depend
exclusively on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms TaoCollatz.tao_collatz
#print axioms TaoCollatz.tao_collatz_quantitative
#print axioms SolveCollatz.Bridge.col_eq_collatzStep
#print axioms SolveCollatz.Bridge.col_iterate_eq_collatzIter
#print axioms SolveCollatz.Bridge.orbitMinLe_iff_colMin_le
#print axioms SolveCollatz.Bridge.orbitMinLe_of_colMin_lt
#print axioms SolveCollatz.Bridge.tendsto_atTop_of_unboundedBelow
#print axioms SolveCollatz.Bridge.harmonicSumNum_cast_eq
#print axioms SolveCollatz.Bridge.logExceptionalNum_cast_eq
#print axioms SolveCollatz.Bridge.hasLogDensityOne_iff_almostAllPos
#print axioms SolveCollatz.Bridge.hasLogDensityOne_of_almostAllPos
#print axioms SolveCollatz.Bridge.bridge_taoAlmostBounded
#print axioms SolveCollatz.Bridge.bridge_tao_log_density_finite_stopping
#print axioms SolveCollatz.Bridge.bridge_tao_log_density_bitLen
#print axioms SolveCollatz.Bridge.bridge_tao_quantitative_orbitMinLe

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``TaoCollatz.tao_collatz,
    ``TaoCollatz.tao_collatz_quantitative,
    ``SolveCollatz.Bridge.col_eq_collatzStep,
    ``SolveCollatz.Bridge.col_iterate_eq_collatzIter,
    ``SolveCollatz.Bridge.orbitMinLe_iff_colMin_le,
    ``SolveCollatz.Bridge.orbitMinLe_of_colMin_lt,
    ``SolveCollatz.Bridge.tendsto_atTop_of_unboundedBelow,
    ``SolveCollatz.Bridge.harmonicSumNum_cast_eq,
    ``SolveCollatz.Bridge.logExceptionalNum_cast_eq,
    ``SolveCollatz.Bridge.hasLogDensityOne_iff_almostAllPos,
    ``SolveCollatz.Bridge.hasLogDensityOne_of_almostAllPos,
    ``SolveCollatz.Bridge.bridge_taoAlmostBounded,
    ``SolveCollatz.Bridge.bridge_tao_log_density_finite_stopping,
    ``SolveCollatz.Bridge.bridge_tao_log_density_bitLen,
    ``SolveCollatz.Bridge.bridge_tao_quantitative_orbitMinLe
  ]
  for decl in targets do
    let axs ← liftCoreM (collectAxioms decl)
    let bad := axs.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "Declaration {decl} depends on disallowed axioms: {bad}"
    IO.println s!"AUDIT OK: {decl} -> {axs.toList}"
