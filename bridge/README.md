# `bridge/` — Isolated Mathlib Bridge for `solve-collatz`

This sub-package lives outside the pure-core `Collatz/` library so that root `lake build`
remains 100% pure Lean 4 core (`leanprover/lean4:v4.37.0-rc1`, zero Mathlib dependency) while
discharging frontier nodes that require external Mathlib formalizations in a single Lean kernel.

## `DIOPH-003`: Unconditional Steiner 1-Circuits & Simons 2-Circuits

- **External dependency:** [`mmusson/collatz`](https://github.com/mmusson/collatz) pinned at
  `f4f7e3d081ab60d1a3e5a39cdc2b7bddc236d0eb` (`leanprover/lean4:v4.34.0-rc2` + Mathlib),
  providing `Collatz.gap_all59` in `papers-lean/irrationality-measure-log2-3/CycleLenPoly59.lean`.
- **Core dependency:** `SolveCollatz.PolyGapBound`,
  `SolveCollatz.no_nontrivial_one_two_circuit_of_polyGapBound_172_58` from
  `../Collatz/Prove/Diophantine/PolyGapBound.lean`, exposed via `SolveCollatzCore` (`srcDir = ".."`)
  with explicit `roots` (avoiding Lake module-prefix collision with `mmusson/collatz`'s `SharedLean`
  `Collatz.*` modules).
- **Toolchain compatibility:** All 19 transitive core modules of `PolyGapBound.lean` (including
  `module` / `public import` / `@[expose] public section` syntax) compile cleanly under
  `leanprover/lean4:v4.34.0-rc2` with zero modifications to root files.
- **Discharged theorems (`Bridge/Dioph003.lean`):**
  - `SolveCollatz.Bridge.bridge_polyGapBound_172_58 : SolveCollatz.PolyGapBound 172 58`
  - `SolveCollatz.Bridge.bridge_no_nontrivial_oneCircuit` / `bridge_not_exists_oneCircuit`
  - `SolveCollatz.Bridge.bridge_no_nontrivial_twoCircuit` / `bridge_not_exists_twoCircuit`
  - `SolveCollatz.Bridge.bridge_no_nontrivial_one_or_two_circuit`

## Building & Auditing

Always fetch prebuilt Mathlib `.olean`s before building:

```bash
cd bridge
lake exe cache get
lake build
```

`Bridge.Audit` verifies `#print axioms` and asserts via `Lean.collectAxioms` that `Collatz.gap_all59`
and every theorem in `SolveCollatz.Bridge` depends only on `[propext, Classical.choice, Quot.sound]`.
