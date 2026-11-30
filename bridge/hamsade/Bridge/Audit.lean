/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Bridge.MCycles

/-!
# Axiom Audit for `Bridge.MCycles`

Verifies in the Lean kernel (`collectAxioms`) that `CollatzMCycles.not_isMCycle_of_le_91_of_barina`
and `SolveCollatz.Bridge.bridge_no_m_cycles_le_91` depend exclusively on the three standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms CollatzMCycles.not_isMCycle_of_le_91_of_barina
#print axioms SolveCollatz.Bridge.bridge_no_m_cycles_le_91

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``CollatzMCycles.not_isMCycle_of_le_91_of_barina,
    ``SolveCollatz.Bridge.bridge_no_m_cycles_le_91
  ]
  for decl in targets do
    let axs ← liftCoreM (collectAxioms decl)
    let bad := axs.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "Declaration {decl} depends on disallowed axioms: {bad}"
    IO.println s!"AUDIT OK: {decl} -> {axs.toList}"
