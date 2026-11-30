# Two-Layer Core + `bridge/` Mathlib Architecture

`solve-anything` separates the **frozen conjecture kernel** from **external Mathlib-backed formalizations** using a two-layer Lake layout. Downstream conjecture repositories stay tiny, fast to verify, and free of Mathlib dependency churn in Layer 1, while still proving end-to-end implications against vetted external Lean libraries in **one Lean kernel** in Layer 2.

---

## Why Two Layers?

1. **Minimal Trusted Computing Base (TCB):** Anyone can audit `Challenge.lean` and `<lean_root>/` in seconds using only core Lean 4—no `Mathlib` import graph in the frozen ground truth.
2. **Fast Default CI:** PRs touching `<lean_root>/`, `frontier/`, `docs/`, or `search/` build in seconds without downloading or rebuilding Mathlib.
3. **Eliminating the Manual Statement-Match Trust Gap:** Relying only on `STATEMENT_MATCHED` by human eye in `frontier/PRIOR_WORK.toml` leaves room for subtle quantifier, coercion, or off-by-one mismatches between an outside theorem and `Challenge.lean`. A `bridge/` sub-package imports **both** `..` (`Challenge`) and the external repository in one Lean module so the Lean kernel itself verifies `ExternalTheorem → ChallengeSubgoal`.

---

## Layer Overview

| Layer | Paths | Dependencies | Purpose | Merge Gate (`scripts/gate.py`) |
|---|---|---|---|---|
| **Layer 1 (Core)** | `Challenge.lean`, `<lean_root>.lean`, `<lean_root>/` | Pure Lean 4 core only (`lakefile.toml` stays dep-free) | Frozen conjecture (`Conjecture`, `Disproof`), core lemmas, Track A/B proofs, counterexample certificates | Eligible for unreviewed auto-merge when `verify` + `gate` pass |
| **Layer 2 (Bridge)** | `bridge/` or `bridge/<dep>/` | Isolated Lake sub-package (`srcDir = "../.."` core slice + Mathlib + vetted external repo) | Kernel-checked bridge theorems importing external Mathlib results into `Challenge.lean` terms, plus space to sharpen external proofs | **Always `HOLD`** for human review of external pins & toolchain compatibility |

---

## Layout of a `bridge/` Sub-Package

Keep all Mathlib and external Lean pins isolated inside `bridge/<dep>/` (for example `bridge/erdos_123/`). Using one sub-package per external dependency lets each bridge match its upstream repo's **exact** `lean-toolchain` and `mathlib4` commit so `lake exe cache get` fetches prebuilt `.olean`s with zero cold Mathlib compilation:

```text
solve-your-conjecture/
├── lakefile.toml          # Layer 1 only: Challenge + <LeanRoot> (no Mathlib)
├── lean-toolchain         # Frozen Lean version
├── Challenge.lean         # Frozen ground truth
├── <LeanRoot>/            # Pure Lean 4 Core / Known / Prove / Disprove
└── bridge/
    └── <dep>/
        ├── lakefile.toml      # `SolveCore` (`srcDir = "../.."`) + vetted external repo
        ├── lake-manifest.json # Pins upstream's exact `mathlib4` commit for cache hits
        ├── lean-toolchain     # Matches upstream external repo's exact Lean release
        ├── Bridge.lean        # Barrel importing Bridge.<Topic> and Bridge.Audit
        ├── Bridge/<Topic>.lean # Proves ExternalTheorem → Challenge / <LeanRoot> target
        └── Bridge/Audit.lean  # Runs `#print axioms` + `Lean.collectAxioms` during `lake build`
```

### Example `bridge/<dep>/lakefile.toml`

Prefer a local `[[lean_lib]]` with `srcDir = "../.."` and explicit `roots` over `[[require]] path = "../.."` — it avoids Lake package/module-prefix collisions when an external repo reuses your namespace, compiles verbatim root `Challenge.lean` + needed `<LeanRoot>.*` modules directly in the upstream kernel (zero duplicated `CoreMirror.lean` files), and keeps all `.olean`s inside `bridge/<dep>/.lake/build/`:

```toml
name = "bridge-<dep>"
version = "0.1.0"
defaultTargets = ["Bridge"]

[leanOptions]
warningAsError = false
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "<external_pkg>"
git = "https://github.com/<owner>/<repo>.git"
rev = "<pinned-40-char-commit-sha>"

[[lean_lib]]
name = "ChallengeCore"
srcDir = "../.."
roots = [
  "Challenge",
  "<LeanRoot>.Core.Basic",
  "<LeanRoot>.Known.<TargetBridge>",
]

[[lean_lib]]
name = "Bridge"
roots = ["Bridge", "Bridge.<Topic>", "Bridge.Audit"]
```

### Example Workflow inside `bridge/<dep>/`

1. **Vet the outside repo first:** Run `scripts/vet_external.py <url> --rev <sha> --root <Pkg> --build` (or dispatch `.github/workflows/vet-external.yml`) and record the result in `frontier/PRIOR_WORK.toml`.
2. **Fetch prebuilt Mathlib oleans (never compile Mathlib from scratch):**
   ```bash
   cd bridge/<dep>
   lake exe cache get
   lake build
   ```
3. **Prove the end-to-end implication in one Lean kernel:** Import `Challenge` / `<LeanRoot>.*` (compiled via `ChallengeCore`) and `<ExternalPkg>` in `Bridge/<Topic>.lean`, translate definitions/types between the two, and verify via `Bridge/Audit.lean` (`Lean.collectAxioms`) that both the imported theorem and every bridged theorem use strictly `[propext, Classical.choice, Quot.sound]`. Always verify via `lake build` (not bare `lake env lean`) so Lake's `--setup` module maps keep `ChallengeCore` and external package namespaces disjoint.
4. **Sharpen or specialize external proofs inside `bridge/<dep>/`:** If an upstream Mathlib theorem proves a slightly weaker bound or uses a different convention, adapt and strengthen it inside `bridge/<dep>/` rather than pulling Mathlib into Layer 1.

---

## Hard Rules & Merge Gate Enforcement

- **Never touch root `lakefile.toml` or `Challenge.lean`:** Root `lakefile.toml` stays free of Mathlib and external dependencies, and `Challenge.lean` remains frozen (`scripts/check_challenge_frozen.py`).
- **`bridge/` always requires human review (`HOLD`):** `scripts/gate.py` explicitly holds all paths under `bridge/` (and excludes `bridge/` from default `auto_paths`). An owner must inspect:
  1. pinned `rev` commits and `lake-manifest.json` integrity,
  2. `lean-toolchain` compatibility between Layer 1 and Layer 2,
  3. `vet_external.py --build` / axiom audit results showing zero `sorry`, `native_decide`, or custom axioms in the imported external dependency.
- **No `lake exe cache get` omitted in CI:** Any optional CI job that builds `bridge/` must run `lake exe cache get` before `lake build` so CI runners fetch Mathlib's binary cache instead of timing out compiling Mathlib from source.
