/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Bridge.PositiveDensity

/-!
# Axiom Audit for `Bridge.PositiveDensity`

Verifies in the Lean kernel (`collectAxioms`) that `positive_density_collatz_reaches_one` and all
theorems in `SolveCollatz.Bridge` depend exclusively on the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms positive_density_collatz_reaches_one
#print axioms SolveCollatz.Bridge.mathlib_pow_eq_instPowNat
#print axioms SolveCollatz.Bridge.instPowNat_pos
#print axioms SolveCollatz.Bridge.tower_rat_cast_eq
#print axioms SolveCollatz.Bridge.tower_nat_eq
#print axioms SolveCollatz.Bridge.natFloor_one_div_mul_eq_div
#print axioms SolveCollatz.Bridge.collatz_eq_collatzStep
#print axioms SolveCollatz.Bridge.reachWithin_to_collatzIter
#print axioms SolveCollatz.Bridge.positiveFraction_of_floor_card
#print axioms SolveCollatz.Bridge.bridge_axiomPositiveDensity
#print axioms SolveCollatz.Bridge.bridge_reach_density
#print axioms SolveCollatz.Bridge.bridge_posdens_163

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``positive_density_collatz_reaches_one,
    ``SolveCollatz.Bridge.mathlib_pow_eq_instPowNat,
    ``SolveCollatz.Bridge.instPowNat_pos,
    ``SolveCollatz.Bridge.tower_rat_cast_eq,
    ``SolveCollatz.Bridge.tower_nat_eq,
    ``SolveCollatz.Bridge.natFloor_one_div_mul_eq_div,
    ``SolveCollatz.Bridge.collatz_eq_collatzStep,
    ``SolveCollatz.Bridge.reachWithin_to_collatzIter,
    ``SolveCollatz.Bridge.positiveFraction_of_floor_card,
    ``SolveCollatz.Bridge.bridge_axiomPositiveDensity,
    ``SolveCollatz.Bridge.bridge_reach_density,
    ``SolveCollatz.Bridge.bridge_posdens_163
  ]
  for decl in targets do
    let axs ← liftCoreM (collectAxioms decl)
    let bad := axs.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "Declaration {decl} depends on disallowed axioms: {bad}"
    IO.println s!"AUDIT OK: {decl} -> {axs.toList}"
