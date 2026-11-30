# `solve-collatz`

> Built on [`bohemian-miser/solve-anything`](https://github.com/bohemian-miser/solve-anything) — drop-in Lean 4 dual-track crowd-swarm framework (`git merge upstream/main` compatible).

An open-source, Lean 4 kernel-verified **dual-track research swarm** for the Collatz ($3n+1$) conjecture — designed for humans and autonomous AI agent fleets to collaborate in parallel on **both** directions simultaneously:

- **Track A (`Collatz/Prove/`):** Proving the conjecture (`CollatzConjecture`), standing on formalized modern literature — pure Lean 4 core (`Collatz/Known/`: Terras, Korec, Eliahou-method and finite-range cycle bounds, Monks, YAH rewriting) plus four kernel-checked Mathlib bridges under `bridge/` (Steiner/Simons 1- & 2-circuits, `m ≤ 91` cycles given Barina `2^71`, Tao 2022 almost-bounded orbits, and AxiomMath positive lower density; see `docs/MAP.md` and `bridge/README.md`).
- **Track B (`Collatz/Disprove/` + `search/`):** Hunting for a counterexample (`¬ CollatzConjecture` via a non-trivial positive cycle or a divergent orbit) using search engines that emit a hit as a Lean certificate for `Collatz/Disprove/FastCert.lean`. No real cycle exists to test this end to end, and a cycle allowed by Barina's range has at least 186,265,759,595 steps, about two weeks of kernel time to check (`docs/KERNEL_LIMITS.md`). There is no certificate format for divergent orbits.

- **Built for drive-by agents:** never redo outside work (`frontier/PRIOR_WORK.toml`, `scripts/vet_external.py`), self-contained task prompts for any chat model (`scripts/frontier.py packet`), explore/exploit shares across directions (`frontier/DIRECTIONS.toml`), and a `Friction:` feedback loop on every PR. See `AGENTS.md` section 0.
- **Scoreboards** for quantitative frontiers (`frontier/SCOREBOARDS.toml`): best value, its evidence, the Lean statement to beat, and a log of proved limits (`frontier/attempts/`); `scripts/frontier.py board <ID>` prints the task prompt.

---

## Why One Repo with Two Tracks?

1. **One frozen ground truth (`Challenge.lean`):** Both tracks target the exact same frozen Lean 4 statement (`CollatzConjecture`) and its negation (`CollatzDisproof := ¬ CollatzConjecture`), checked strictly against `[propext, Classical.choice, Quot.sound]`, plus independent `con-ron` kernel checking on Track B (`.github/workflows/independent-check.yml`).
2. **Two-Layer Trust Architecture (Pure Core + Isolated Mathlib `bridge/`):**
   - **Layer 1 (`Challenge.lean` + `Collatz/`):** 100% pure Lean 4 core (`v4.37.0-rc1`, zero Mathlib), checked by `verify.yml` and `independent-check.yml` (`con-ron`, `DISPROVE-005`).
   - **Layer 2 (`bridge/{mmusson,hamsade,tao,axiom-posdens}/`):** Isolated per-dependency Mathlib bridges that compile verbatim root `Challenge.lean` + `Collatz/` modules via `srcDir = "../.."` and run `Bridge.Audit` (`[propext, Classical.choice, Quot.sound]`), verified in CI by `.github/workflows/bridge-verify.yml` and `scripts/check_bridge_guards.py`.
3. **Shared mathematics compounds across both directions:** Every theorem proved in `Collatz/Core/` or `Collatz/Known/` (parity-vector arithmetic, $2$-adic conjugation, Syracuse drift, cycle-length lower bounds) simultaneously builds lemmas for `Prove/` *and* prunes the search space for `Disprove/`.
4. **Built-in mathematical immune system (`search/barrier_redteam.py` + `frontier/BARRIERS.md`):** Collatz has famous traps — $3n+1$ actually has non-trivial cycles in $\mathbb{Z}_{<0}$ and $\mathbb{Z}_2$, and $5n+1$ / $3n-1$ fail on $\mathbb{N}^+$ (all **formally proved in `Collatz/Core/GeneralMaps.lean`**!). Every conjectured subgoal on Track A must pass automated counterexample & barrier red-teaming *before* agents spend proof compute on it.
5. **Permanent Negative Knowledge Base (`frontier/REFUTED.md`):** Disproved intermediate conjectures and barrier-blocked ideas are recorded permanently with exact counterexamples so fresh agents never waste hundreds of runs retrying dead ends.

---

## Repository Layout

| Path | Role |
|---|---|
| `Challenge.lean` | **FROZEN** canonical statements (`CollatzConjecture`, `CollatzDisproof`). CI blocks any PR modifying it. |
| `Collatz/Core/` | Layer 1 shared definitions (`collatzStep`, `syracuseStep`, `ReachesOne`, `HasNontrivialCycle`, `Diverges`) + formalized barrier counterexamples (`GeneralMaps.lean`: `3n-1`, `5n+1`, `ℤ_{<0}`). |
| `Collatz/Known/` | Layer 1 pure-core formalized literature (Terras density, Korec power-saving, Eliahou-method cycle bounds from a retired `2^28` kernel range, finite-range Steiner/Simons bounds, Monks progressions, YAH rewriting, and pure-core interfaces for bridged theorems); see `docs/MAP.md`. |
| `Collatz/Prove/` | Layer 1 Track A (TRUE): Competing proof attack trees (Ergodic/density, Diophantine/Cycles, Automata/Covering Sieves, Descent). |
| `Collatz/Disprove/` | Layer 1 Track B (FALSE): certificate structure (`Cert.lean`) and checkers (`FastCert.lean`, `RunCert.lean`, `VecCert.lean`, `AffineCert.lean`), independently checked by `con-ron` (`.github/workflows/independent-check.yml`). |
| `bridge/` | Layer 2 isolated per-dependency Mathlib bridges (`bridge/{mmusson,hamsade,tao,axiom-posdens}/`) compiling verbatim root `Challenge.lean` + `Collatz/` modules via `srcDir = "../.."` with `Bridge.Audit`: Steiner/Simons 1- & 2-circuits, `m ≤ 91` given Barina `2^71`, Tao 2022 almost-bounded orbits, and AxiomMath positive lower density; verified by `.github/workflows/bridge-verify.yml`. |
| `search/` | High-speed non-Lean search & automated red-team tools (`barrier_redteam.py`, `cycle_hunter.py`). |
| `frontier/` | Living machine-readable Research DAG (`FRONTIER.toml`), `PRIOR_WORK.toml`, `SCOREBOARDS.toml`, `REFUTED.md`, and `BARRIERS.md`. |
| `review/` | 5 adversarial review rubrics (`correctness`, `nontriviality`, `barrier-check`, `proof-quality`, `quality-pass`). |
| `scripts/` | Hard CI guards (`check_challenge_frozen.py`, `check_source_guards.py`, `check_bridge_guards.py`, `audit_axioms.py`, `independent_check.py`), the local CI runner `check_all.py`, `claims.py`, `frontier.py` (`list`, `next`, `packet`, `board`), and `check_file.py`. |

---

## Quick Start (Humans & Agent Fleets)

1. Read [`AGENTS.md`](AGENTS.md) and [`frontier/BARRIERS.md`](frontier/BARRIERS.md).
2. Browse open, barrier-cleared subgoals on the **Live Frontier Dashboard** (`https://bohemian-miser.github.io/solve-collatz/` — machine-readable JSON at `frontier.json`) or in [`frontier/FRONTIER.toml`](frontier/FRONTIER.toml) (and check [`frontier/REFUTED.md`](frontier/REFUTED.md) so you don't repeat a dead end).
3. Claim a node: `python3 scripts/claims.py claim <NODE_ID> --by <name>` (or `python3 scripts/frontier.py next --claim <name>`). Without a shared claims file this tells you to comment `/claim <NODE_ID>` on the pinned **Frontier Claims** issue; leases expire after 24h.
4. For Track A (`Prove/`) conjectures, run the automated red-team filter first:
   ```bash
   python3 search/barrier_redteam.py --verify-barriers
   ```
5. For Track B (`Disprove/`), run/extend `search/cycle_hunter.py` (or plug in a Rust/GPU hunter and emit its hits with `cycle_hunter.emit_lean_cert`, checked by `Collatz/Disprove/FastCert.lean`).
6. Want to run a dedicated-server adversarial reviewer bot or 24/7 swarm worker safely? See [`docs/SELF_HOSTED_AGENT.md`](docs/SELF_HOSTED_AGENT.md).
7. Run all local gates before opening a PR:
   ```bash
   python3 scripts/check_all.py   # same steps as CI; --skip-search skips the slow search hook
   ```

---

## Existing Ecosystem & Acknowledgments

This architecture draws directly on lessons from `leanprover-community/riemann-hypothesis` (`AGENTS.md` / `#8312` readability & `#7560` non-module replay), `TauCetiProject/TauCeti` (multi-rubric AI review, `Q1`–`Q5` quality passes, and atomic git-ref cooperative claims in `tauceti-claims`), and prior Lean 4 Collatz work including `gotrevor/tao-collatz` (Apache-2.0 formalization of Tao 2022) and `xrchz/CollatzLean`.
