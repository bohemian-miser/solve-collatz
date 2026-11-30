# `bridge/` — Isolated Per-Dependency Mathlib Bridges for `solve-collatz`

The root `Collatz/` library is intentionally **pure Lean 4 core** (`leanprover/lean4:v4.37.0-rc1`,
zero Mathlib dependency) so that `Challenge.lean` and core proofs build fast, stay inspectable, and
pass `scripts/audit_axioms.py` without external dependencies.

External Lean/Mathlib formalizations cannot be unified into a single `bridge/` package because the
upstream repositories pin **distinct** `lean-toolchain` and `mathlib4` commits (forcing them onto a
single Mathlib release breaks proofs across API deprecations and prevents `lake exe cache get` from
fetching prebuilt `.olean`s). Instead, each external dependency lives in its own isolated
sub-package under `bridge/<pkg>/`.

## Per-Dependency Sub-Package Layout

| Sub-package | Frontier Node | Upstream Repo & Rev | `lean-toolchain` | Status |
|---|---|---|---|---|
| `bridge/mmusson/` | `BRIDGE-001` (`DIOPH-003`) | [`mmusson/collatz`](https://github.com/mmusson/collatz) @ `f4f7e3d` | `leanprover/lean4:v4.34.0-rc2` | **PROVED** (`PolyGapBound 172 58`, 1- & 2-circuits) |
| `bridge/hamsade/` | `BRIDGE-002` | [`hamsade-google/collatz-mcycles-lean`](https://github.com/hamsade-google/collatz-mcycles-lean) @ `7938ce2` | `leanprover/lean4:v4.35.0` | **PROVED** (`no_m_cycles_le_91` given `hBarina`) |
| `bridge/axiom-posdens/` | `BRIDGE-003` | [`AxiomMath/CollatzPositiveDensity`](https://github.com/AxiomMath/CollatzPositiveDensity) @ `c2e1f71` | `leanprover/lean4:v4.35.0-rc2` | **PROVED** (`AxiomPositiveDensity`, `REACH-DENSITY`, `posdens_163`) |
| `bridge/tao/` | `BRIDGE-004` | [`gotrevor/tao-collatz`](https://github.com/gotrevor/tao-collatz) @ `907302e` | `leanprover/lean4:v4.36.0` | **PROVED** (`TaoAlmostBoundedConjecture` & `KNOWN-004` corollaries) |

## How `srcDir = "../.."` Avoids Definition Copy-Paste

Each `bridge/<pkg>/lakefile.toml`:

1. Pins the upstream repo's **exact** `lean-toolchain` and `lake-manifest.json` (`mathlib4` rev),
   so `lake exe cache get` downloads prebuilt Mathlib `.olean`s in seconds with **zero** cold
   Mathlib compilation.
2. Declares a local `[[lean_lib]] name = "SolveCollatzCore"` with `srcDir = "../.."` and an
   explicit `roots` list naming only `Challenge` and the required `Collatz.*` pure-core modules.
   Because `solve-collatz`'s pure-core modules compile verbatim under `v4.34.0-rc2+` (including
   `module` / `public import` / `@[expose] public section` syntax), Lake compiles the **actual**
   root `.lean` files directly in the upstream kernel—eliminating duplicated `CoreMirror.lean`
   files and any risk of definition drift.
3. Isolates all Mathlib and `SolveCollatzCore` `.olean`s inside `bridge/<pkg>/.lake/build/`, leaving
   root `.lake/build/` and all frozen root files completely untouched.
4. Includes a `Bridge.Audit` root module running `#print axioms` and `Lean.collectAxioms` during
   `lake build` to enforce `[propext, Classical.choice, Quot.sound]` only.

## Verifying `bridge/mmusson/` (`BRIDGE-001` / `DIOPH-003`)

- **Core slice bridged:** `SolveCollatz.PolyGapBound 172 58` and
  `SolveCollatz.no_nontrivial_one_two_circuit_of_polyGapBound_172_58` from
  `Collatz/Prove/Diophantine/PolyGapBound.lean`, discharged definitionally by `Collatz.gap_all59`
  (`papers-lean/irrationality-measure-log2-3/CycleLenPoly59.lean`).
- **Discharged theorems (`bridge/mmusson/Bridge/Dioph003.lean`):**
  - `SolveCollatz.Bridge.bridge_polyGapBound_172_58`
  - `SolveCollatz.Bridge.bridge_no_nontrivial_oneCircuit` / `bridge_not_exists_oneCircuit`
  - `SolveCollatz.Bridge.bridge_no_nontrivial_twoCircuit` / `bridge_not_exists_twoCircuit`
  - `SolveCollatz.Bridge.bridge_no_nontrivial_one_or_two_circuit`

Run inside `bridge/mmusson/`:

```bash
cd bridge/mmusson
lake exe cache get
lake build
```

Note: always verify with `lake build` (not bare `lake env lean`), because `lake build` passes
explicit `--setup` module maps that keep `SolveCollatzCore`'s `Collatz.*` modules disjoint from
`mmusson/collatz`'s `SharedLean` `Collatz.*` modules. `Bridge.Audit` runs automatically as part of
`lake build` and asserts standard axioms only on `Collatz.gap_all59` and all six
`SolveCollatz.Bridge.*` theorems.

## Verifying `bridge/hamsade/` (`BRIDGE-002`)

- **Core slice bridged:** `SolveCollatz.IsMCircuitCycle` (`Collatz/Prove/Diophantine/MCircuit.lean`)
  and `SolveCollatz.HasFiniteStoppingTime` (`Collatz/Known/TerrasDensity.lean`), discharged for
  `cs.length ≤ 91` from `CollatzMCycles.not_isMCycle_of_le_91_of_barina` (`CollatzMCycles/Le91.lean`).
- **Minimal-period `Nodup` projection:** `IsMCircuitCycle cs n` allows non-primitive (repeated)
  circuits, so `Bridge/MCycles.lean` projects onto the minimal positive `collatzShortcut`-period
  `p ∣ mCircuitS cs`, giving `IsMCycle m₀ n` with `1 ≤ m₀ ≤ cs.length`.
- **`Challenge` disambiguation:** `hamsade-google/collatz-mcycles-lean` exposes a `Challenge`
  library in its own `lakefile.toml`, which collides with root `Challenge.lean` if both live in
  the same Lake workspace. `bridge/hamsade/core/` builds `SolveCollatzCore` (`srcDir = "../../.."`,
  11 verbatim root modules) in isolation, and `bridge/hamsade/lakefile.lean` (`solveCollatzCore`
  target) runs it automatically before `Bridge.MCycles` and `Bridge.Audit`.
- **Discharged theorem (`bridge/hamsade/Bridge/MCycles.lean`):**
  - `SolveCollatz.Bridge.bridge_no_m_cycles_le_91`

Run inside `bridge/hamsade/`:

```bash
cd bridge/hamsade
lake update
lake exe cache get
lake build
```

`Bridge.Audit` runs automatically as part of `lake build` and asserts `[propext, Classical.choice,
Quot.sound]` only on `CollatzMCycles.not_isMCycle_of_le_91_of_barina` and
`SolveCollatz.Bridge.bridge_no_m_cycles_le_91`.

## Verifying `bridge/tao/` (`BRIDGE-004` / `IMPORT-001` / `IMPORT-004`)

- **Core slice bridged:** `SolveCollatz.TaoAlmostBoundedConjecture`, `SolveCollatz.OrbitMinLe`,
  `SolveCollatz.HasLogDensityOne`, and the `KNOWN-004` corollaries from
  `Collatz/Known/TaoBridge.lean`, discharged directly from `TaoCollatz.tao_collatz` and
  `TaoCollatz.tao_collatz_quantitative` (`gotrevor/tao-collatz` @ `907302e`, `v4.36.0`).
- **Discharged theorems (`bridge/tao/Bridge/Tao.lean`):**
  - `SolveCollatz.Bridge.bridge_taoAlmostBounded`
  - `SolveCollatz.Bridge.bridge_tao_log_density_finite_stopping`
  - `SolveCollatz.Bridge.bridge_tao_log_density_bitLen`
  - `SolveCollatz.Bridge.bridge_tao_quantitative_orbitMinLe`

Run inside `bridge/tao/`:

```bash
cd bridge/tao
lake exe cache get
lake build
```

`Bridge.Audit` runs automatically as part of `lake build` and asserts `[propext, Classical.choice,
Quot.sound]` only on `TaoCollatz.tao_collatz`, `TaoCollatz.tao_collatz_quantitative`, and all 12
`SolveCollatz.Bridge.*` theorems.

## Verifying `bridge/axiom-posdens/` (`BRIDGE-003` / `IMPORT-005`)

- **Core slice bridged:** `SolveCollatz.AxiomPositiveDensity`, `reach_density_of_positiveFraction`,
  and `posdens_163` (`Collatz/Known/PositiveDensityBridge.lean`), discharged directly from
  `positive_density_collatz_reaches_one` (`AxiomMath/CollatzPositiveDensity` @ `c2e1f71`,
  `v4.35.0-rc2`).
- **`Challenge` disambiguation & symbolic tower:** `bridge/axiom-posdens/core/` compiles the
  verbatim 3-module `SolveCollatzCore` slice (`srcDir = "../../.."`) cleanly outside `CollatzPosDens`'s
  workspace, and `Bridge/PositiveDensity.lean` bridges core `@instPowNat` vs Mathlib
  `@Monoid.toNPow` symbolically for arbitrary `(a, b, c, d)` so `2 ^ 2 ^ 2 ^ 163` is never reduced.
- **Discharged theorems (`bridge/axiom-posdens/Bridge/PositiveDensity.lean`):**
  - `SolveCollatz.Bridge.bridge_axiomPositiveDensity`
  - `SolveCollatz.Bridge.bridge_reach_density`
  - `SolveCollatz.Bridge.bridge_posdens_163`

Run inside `bridge/axiom-posdens/`:

```bash
cd bridge/axiom-posdens
lake exe cache get
lake build
```

`Bridge.Audit` runs automatically as part of `lake build` and asserts `[propext, Classical.choice,
Quot.sound]` only on `positive_density_collatz_reaches_one` and all 11 `SolveCollatz.Bridge.*`
theorems.
