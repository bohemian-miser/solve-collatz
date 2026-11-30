/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Bridge.Dioph003

/-!
# Axiom Audit for `Bridge.Dioph003`

Verifies in the Lean kernel (`collectAxioms`) that `Collatz.gap_all59` and all theorems in
`SolveCollatz.Bridge` depend exclusively on the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Collatz.gap_all59
#print axioms SolveCollatz.Bridge.bridge_polyGapBound_172_58
#print axioms SolveCollatz.Bridge.bridge_no_nontrivial_oneCircuit
#print axioms SolveCollatz.Bridge.bridge_not_exists_oneCircuit
#print axioms SolveCollatz.Bridge.bridge_no_nontrivial_twoCircuit
#print axioms SolveCollatz.Bridge.bridge_not_exists_twoCircuit
#print axioms SolveCollatz.Bridge.bridge_no_nontrivial_one_or_two_circuit

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``Collatz.gap_all59,
    ``SolveCollatz.Bridge.bridge_polyGapBound_172_58,
    ``SolveCollatz.Bridge.bridge_no_nontrivial_oneCircuit,
    ``SolveCollatz.Bridge.bridge_not_exists_oneCircuit,
    ``SolveCollatz.Bridge.bridge_no_nontrivial_twoCircuit,
    ``SolveCollatz.Bridge.bridge_not_exists_twoCircuit,
    ``SolveCollatz.Bridge.bridge_no_nontrivial_one_or_two_circuit
  ]
  for decl in targets do
    let axs ← liftCoreM (collectAxioms decl)
    let bad := axs.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "Declaration {decl} depends on disallowed axioms: {bad}"
    IO.println s!"AUDIT OK: {decl} -> {axs.toList}"
